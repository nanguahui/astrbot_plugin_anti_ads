"""QQ 官方群引流图片/文字自动撤回插件。

监听 QQ 官方机器人收到的群消息，把消息里的图片或可疑文字交给 AstrBot
当前配置的视觉/文本模型判断是否为引流广告；命中后撤回原消息，并按同一
群、同一成员的命中次数执行禁言或移出群聊。

依赖 QQ 官方平台的群管理接口：
- 撤回群消息：DELETE /v2/groups/{group_openid}/messages/{message_id}（2 分钟内有效）
- 设置群成员禁言：POST /v2/groups/{group_openid}/restrict_chat_setting
- 群成员批量移除：POST /v2/groups/{group_openid}/batch_remove_members
"""

from __future__ import annotations

import asyncio
import base64
import hashlib
import json
import re
import shutil
import time
from datetime import datetime, timedelta, timezone
from typing import Any
from urllib.parse import quote

import aiohttp

from astrbot.api import logger
from astrbot.api.event import AstrMessageEvent, MessageChain, filter
from astrbot.api.message_components import At, Image, Plain
from astrbot.api.star import Context, Star, StarTools, register

API_BASE = "https://api.bot.qq.com"
TOKEN_URL = "https://bots.qq.com/app/getAppAccessToken"
CN_TZ = timezone(timedelta(hours=8))
MAX_IMAGES_PER_MESSAGE = 3  # 一条消息最多看几张图
CLASSIFY_TIMEOUT_SECONDS = 90  # 模型识别超时时间

PRESET_VIOLATION_TYPES = [
    "外链网址",
    "二维码",
    "微信号",
    "QQ号/群号",
    "手机号",
    "图片广告",
    "文字广告",
    "色情低俗",
    "约炮招嫖",
    "卖片资源",
    "兼职刷单",
    "返利拉人头",
    "贷款理财投资",
    "博彩赌博",
    "游戏外挂",
    "账号交易",
    "代充代练",
    "AI号池/API代理",
    "虚拟资源/课程",
    "商品推销",
    "求职招聘",
    "诱导分享",
    "抽奖中奖",
    "诈骗钓鱼",
    "其他引流广告",
]
PRESET_VIOLATION_TYPE_SET = set(PRESET_VIOLATION_TYPES)

_COMMON_SAFETY_RULE = """安全要求（必须遵守）：
- reason 里绝对不能出现、复述或改写任何网址、域名、群号、QQ号、微信号、手机号、二维码内容，也不要引用消息原文里的句子；只写概括性理由。
- category 只能从下面选一个：外链引流、加群引流、色情低俗引流、兼职返利广告、其他引流广告、非引流。
- violation_types 只能从下面预设的违规类型里选，可多选，不能自造新词，不能重复：
__PRESET_TYPES__
- 如果无法对应任何预设类型，violation_types 返回空数组 []。
只输出一行严格 JSON，不要代码块、不要多余文字，格式：
{"is_ad": true 或 false, "category": "外链引流", "violation_types": ["外链网址", "图片广告"], "reason": "不超过30字的中文概括理由", "confidence": 0到1之间的数字}""".replace(
    "__PRESET_TYPES__", "、".join(PRESET_VIOLATION_TYPES)
)

CLASSIFY_PROMPT = (
    """你是 QQ 群聊管理员助手，任务是识别群里的引流广告图片。
每次都是独立审核：只根据本条消息里的图片（可能有多张，也可能附带文字）判断，不要参考、引用或延续任何历史对话、上下文、记忆或缓存。
判断它是否在把群成员往群外引流或发布广告。典型特征（命中任意一条即可算引流）：
- 引导加好友、加群、私聊：出现微信号、QQ号、群号、手机号、二维码、链接等联系方式；
- 诱导扫码、点击链接、私聊领取、免费领资源等话术；
- 兼职刷单、日结、返佣、兼职赚钱、贷款、博彩、投资、中奖等推广内容；
- 色情、约炮、卖片、资源站等推广内容；
- 图片主体就是广告海报、二维码名片或聊天截图里在拉人。
注意：普通聊天图片、表情包、生活照、学习资料、没有联系方式和诱导话术的图片不算引流。
"""
    + _COMMON_SAFETY_RULE
)

TEXT_CLASSIFY_PROMPT = (
    """你是 QQ 群聊管理员助手，任务是识别群里的引流广告文字消息。
每次都是独立审核：只根据下面这条消息判断，不要参考、引用或延续任何历史对话、上下文、记忆或缓存。
判断下面这条群消息是否在把群成员往群外引流或发布广告。典型特征（命中任意一条即可算引流）：
- 引导加好友、加群、私聊：出现微信号、QQ号、群号、手机号、二维码、链接等联系方式；
- 诱导扫码、点击链接、私聊领取、免费领资源等话术；
- 卖号、代充、API 号池、代理、接下游、下游对接、价格倍率推广等招揽生意内容；
- 兼职刷单、日结、返佣、兼职赚钱、贷款、博彩、投资、中奖等推广内容；
- 色情、约炮、卖片、资源站等推广内容。
注意：普通聊天、提问、学习讨论、没有联系方式和招揽话术的消息不算引流。
"""
    + _COMMON_SAFETY_RULE
    + "\n\n群消息原文：\n{text}"
)

# 对外提示里只说固定类别，绝不复述违规内容本身
CATEGORY_LABELS = {
    "外链引流": "引导访问站外链接",
    "加群引流": "引导加群或添加联系方式",
    "色情低俗引流": "涉低俗内容引流",
    "兼职返利广告": "发布兼职返利广告",
    "其他引流广告": "发布引流广告",
}
DEFAULT_PUBLIC_REASON = "发布引流广告"

# 文字消息初筛：包含下面任意特征才交给模型判断，避免每条普通聊天都请求模型
SUSPECT_TEXT = re.compile(
    r"(?:q|qq|扣扣|企鹅)?\s*群\s*[:：]?\s*\d{5,12}"
    r"|\d{5,12}\s*(?:的)?\s*(?:群|人)"
    r"|微信|vx|wx|v信|weixin|加我|私聊|私信|滴滴|扫码|二维码"
    r"|https?://|www\.|t\.me/"
    r"|接下游|下游对接|代理|返利|返佣|日结|兼职|刷单|特价|优惠|折扣"
    r"|免费领|领福利|资源|约炮|看片|色情|卖号|代充|上车|落地页",
    re.IGNORECASE,
)

# 用于统计消息文字里出现的链接/域名，只用于给“违规类型”归类
URL_PATTERN = re.compile(
    r"https?://[^\s]+"
    r"|www\.[^\s]+"
    r"|\b(?:[a-zA-Z0-9-]+\.)+(?:com|cn|net|org|cc|top|xyz|vip|io|me|info"
    r"|shop|club|site|online|app|link|live|tv|co|la|fun|icu|buzz|pro|asia"
    r"|mobi|name|work|today|world)\b",
    re.IGNORECASE,
)


@register(
    "astrbot_plugin_anti_ads",
    "nangua",
    "QQ 官方群引流消息自动撤回、递增处罚与入群审查",
    "1.5.0",
)
class AntiAdsPlugin(Star):
    def __init__(self, context: Context, config: Any = None):
        super().__init__(context)
        self.config = config or {}
        self._data_dir = StarTools.get_data_dir("astrbot_plugin_anti_ads")
        self._state_path = self._data_dir / "state.json"
        self._log_path = self._data_dir / "events.jsonl"
        self._evidence_dir = self._data_dir / "evidence"
        self._state = self._load_state()
        self._state_lock = asyncio.Lock()
        self._token_lock = asyncio.Lock()
        self._token_cache: dict[str, tuple[str, float]] = {}
        self._seen_ids: dict[str, float] = {}
        self._last_cleanup = 0.0
        self._groups: set[str] = {
            str(g) for g in self._state.get("groups", []) if g
        }
        self._kicked: dict[str, dict] = self._state.get("kicked", {})
        self._join_attempted: dict[str, float] = {}
        self._join_lock = asyncio.Lock()
        self._poll_task: asyncio.Task | None = None
        self._cleanup_old_evidence()
        self._ensure_join_poller()

    # ---------- 配置 / 状态 ----------

    def _cfg(self, key: str, default: Any) -> Any:
        try:
            value = self.config.get(key, default)
        except Exception:
            return default
        return default if value is None else value

    def _load_state(self) -> dict:
        try:
            if self._state_path.exists():
                data = json.loads(self._state_path.read_text("utf-8"))
                if isinstance(data, dict) and isinstance(data.get("counts"), dict):
                    data.setdefault("groups", [])
                    data.setdefault("kicked", {})
                    return data
        except Exception as exc:
            logger.warning(f"[anti_ads] 读取状态文件失败，按空状态处理: {exc}")
        return {"counts": {}, "groups": [], "kicked": {}}

    def _save_state(self) -> None:
        try:
            tmp = self._state_path.with_suffix(".json.tmp")
            tmp.write_text(json.dumps(self._state, ensure_ascii=False), "utf-8")
            tmp.replace(self._state_path)
        except Exception as exc:
            logger.error(f"[anti_ads] 保存状态文件失败: {exc}")

    def _remember_group(self, group_id: str) -> None:
        if group_id and group_id not in self._groups:
            self._groups.add(group_id)
            self._state["groups"] = sorted(self._groups)
            self._save_state()

    def _remember_kicked(
        self,
        group_id: str,
        sender_id: str,
        sender_name: str,
        public_reason: str,
    ) -> None:
        self._kicked[f"{group_id}|{sender_id}"] = {
            "time": datetime.now(CN_TZ).isoformat(timespec="seconds"),
            "sender_name": sender_name,
            "reject_reason": f"因为{public_reason}被踢出群聊，暂不接受再次入群。",
        }
        self._state["kicked"] = self._kicked
        self._save_state()

    async def _register_hit(self, key: str, window_seconds: float) -> int:
        async with self._state_lock:
            now = time.time()
            counts = self._state.setdefault("counts", {})
            hits = [
                float(t)
                for t in counts.get(key, [])
                if now - float(t) <= window_seconds
            ]
            hits.append(now)
            counts[key] = hits
            # 顺手清掉过期记录，防止状态文件无限变大
            for other_key in list(counts.keys()):
                if other_key == key:
                    continue
                kept = [
                    float(t)
                    for t in counts[other_key]
                    if now - float(t) <= window_seconds
                ]
                if kept:
                    counts[other_key] = kept
                else:
                    counts.pop(other_key, None)
            self._save_state()
            return len(hits)

    async def _reset_hits(self, key: str) -> None:
        async with self._state_lock:
            counts = self._state.setdefault("counts", {})
            if key in counts:
                counts.pop(key, None)
                self._save_state()

    def _log_event(self, record: dict) -> None:
        try:
            record = {
                "time": datetime.now(CN_TZ).isoformat(timespec="seconds"),
                **record,
            }
            with self._log_path.open("a", encoding="utf-8") as fh:
                fh.write(json.dumps(record, ensure_ascii=False) + "\n")
        except Exception as exc:
            logger.error(f"[anti_ads] 写事件日志失败: {exc}")

    # ---------- 证据留存 ----------

    @staticmethod
    def _guess_image_ext(data: bytes) -> str:
        if data.startswith(b"\xff\xd8\xff"):
            return ".jpg"
        if data.startswith(b"\x89PNG\r\n\x1a\n"):
            return ".png"
        if data[:6] in (b"GIF87a", b"GIF89a"):
            return ".gif"
        if data[:4] == b"RIFF" and data[8:12] == b"WEBP":
            return ".webp"
        if data[:2] == b"BM":
            return ".bmp"
        return ".bin"

    def _cleanup_old_evidence(self) -> None:
        try:
            keep_days = max(int(self._cfg("evidence_keep_days", 30)), 1)
            if self._evidence_dir.exists():
                today = datetime.now(CN_TZ).date()
                for date_dir in self._evidence_dir.iterdir():
                    if not date_dir.is_dir():
                        continue
                    try:
                        day = datetime.strptime(date_dir.name, "%Y-%m-%d").date()
                    except ValueError:
                        continue
                    if (today - day).days > keep_days:
                        shutil.rmtree(date_dir, ignore_errors=True)
        except Exception as exc:
            logger.error(f"[anti_ads] 清理旧证据失败: {exc}")
        self._last_cleanup = time.time()

    def _save_evidence(
        self,
        *,
        group_id: str,
        sender_id: str,
        sender_name: str,
        message_id: str,
        message_text: str,
        image_blobs: list[bytes],
        reason: str,
        confidence: float,
        record: dict,
    ) -> str | None:
        if not bool(self._cfg("evidence_enabled", True)):
            return None
        try:
            now = datetime.now(CN_TZ)
            msg_hash = hashlib.sha1(message_id.encode("utf-8")).hexdigest()[:8]
            safe_name = (
                re.sub(r"[^\w\u4e00-\u9fff-]+", "_", sender_name or "")
                .strip("_")[:20]
                or "unknown"
            )
            case_dir = (
                self._evidence_dir
                / now.strftime("%Y-%m-%d")
                / f"{now.strftime('%H%M%S')}_{safe_name}_{msg_hash}"
            )
            case_dir.mkdir(parents=True, exist_ok=True)
            image_files: list[str] = []
            for idx, blob in enumerate(image_blobs, start=1):
                fname = f"image_{idx}{self._guess_image_ext(blob)}"
                (case_dir / fname).write_bytes(blob)
                image_files.append(fname)
            if message_text:
                (case_dir / "text.txt").write_text(message_text, encoding="utf-8")
            evidence = {
                **record,
                "time": now.isoformat(timespec="seconds"),
                "group_id": group_id,
                "sender_id": sender_id,
                "sender_name": sender_name,
                "message_id": message_id,
                "text": message_text,
                "images": image_files,
                "reason": reason,
                "confidence": confidence,
            }
            (case_dir / "record.json").write_text(
                json.dumps(evidence, ensure_ascii=False, indent=2),
                encoding="utf-8",
            )
            if time.time() - self._last_cleanup > 3600:
                self._cleanup_old_evidence()
            return str(case_dir)
        except Exception as exc:
            logger.error(f"[anti_ads] 保存证据失败: {exc}", exc_info=True)
            return None

    def _is_duplicate(self, message_id: str) -> bool:
        now = time.time()
        last = self._seen_ids.get(message_id)
        if last is not None and now - last < 600:
            return True
        self._seen_ids[message_id] = now
        if len(self._seen_ids) > 500:
            for key in list(self._seen_ids)[:100]:
                self._seen_ids.pop(key, None)
        return False

    # ---------- QQ 官方接口 ----------

    def _credentials(self, event: AstrMessageEvent | None = None) -> tuple[str, str]:
        appid = secret = ""
        if event is not None:
            try:
                platform = self.context.get_platform_inst(event.get_platform_id())
                appid = str(getattr(platform, "appid", "") or "")
                secret = str(getattr(platform, "secret", "") or "")
            except Exception:
                pass
        if not (appid and secret):
            try:
                for platform in self.context.platform_manager.platform_insts:
                    if platform.meta().name == "qq_official":
                        appid = str(getattr(platform, "appid", "") or "")
                        secret = str(getattr(platform, "secret", "") or "")
                        if appid and secret:
                            break
            except Exception:
                pass
        if not (appid and secret):
            try:
                config = self.context.get_config()
                for item in config.get("platform", []):
                    if item.get("type") == "qq_official" and item.get(
                        "enable", True
                    ):
                        appid = str(item.get("appid") or "")
                        secret = str(item.get("secret") or "")
                        if appid and secret:
                            break
            except Exception:
                pass
        return appid, secret

    async def _get_access_token(self, appid: str, secret: str) -> str | None:
        async with self._token_lock:
            now = time.time()
            cached = self._token_cache.get(appid)
            if cached and cached[1] > now + 60:
                return cached[0]
            try:
                timeout = aiohttp.ClientTimeout(total=15)
                async with aiohttp.ClientSession(timeout=timeout) as session:
                    async with session.post(
                        TOKEN_URL,
                        json={"appId": appid, "clientSecret": secret},
                    ) as resp:
                        text = await resp.text()
                        if resp.status != 200:
                            logger.error(
                                f"[anti_ads] 获取 access_token 失败: "
                                f"HTTP {resp.status} {text[:200]}"
                            )
                            return None
                        data = json.loads(text)
                token = str(data.get("access_token") or "")
                if not token:
                    logger.error(
                        f"[anti_ads] 获取 access_token 返回为空: {text[:200]}"
                    )
                    return None
                expires_in = int(data.get("expires_in") or 0)
                self._token_cache[appid] = (
                    token,
                    now + max(expires_in, 60),
                )
                return token
            except Exception as exc:
                logger.error(f"[anti_ads] 获取 access_token 异常: {exc}")
                return None

    async def _qq_call(
        self,
        event: AstrMessageEvent | None,
        method: str,
        path: str,
        payload: dict | None = None,
    ) -> tuple[bool, str]:
        appid, secret = self._credentials(event)
        if not appid or not secret:
            return False, "未找到 QQ 官方机器人的 appid/secret"
        token = await self._get_access_token(appid, secret)
        if not token:
            return False, "获取 access_token 失败"
        headers = {
            "Authorization": f"QQBot {token}",
            "Content-Type": "application/json",
        }
        try:
            timeout = aiohttp.ClientTimeout(total=15)
            async with aiohttp.ClientSession(timeout=timeout) as session:
                async with session.request(
                    method,
                    API_BASE + path,
                    headers=headers,
                    json=payload,
                ) as resp:
                    text = await resp.text()
                    if 200 <= resp.status < 300:
                        return True, text
                    return False, f"HTTP {resp.status} {text[:300]}"
        except Exception as exc:
            return False, f"请求异常: {exc}"

    async def _recall(
        self, event: AstrMessageEvent, group_id: str, message_id: str
    ) -> tuple[bool, str]:
        return await self._qq_call(
            event,
            "DELETE",
            f"/v2/groups/{group_id}/messages/{message_id}",
        )

    async def _mute(
        self,
        event: AstrMessageEvent,
        group_id: str,
        member_openid: str,
        seconds: int,
    ) -> tuple[bool, str]:
        expire = datetime.now(CN_TZ) + timedelta(seconds=max(seconds, 1))
        member = {
            "op": "add",
            "member_openid": member_openid,
            "mute_expire_at": expire.isoformat(timespec="seconds"),
        }
        path = f"/v2/groups/{group_id}/restrict_chat_setting"
        ok, detail = await self._qq_call(
            event, "POST", path, {"members": [member]}
        )
        if not ok:
            # 已经在禁言状态时用 update 再试一次
            member["op"] = "update"
            ok2, detail2 = await self._qq_call(
                event, "POST", path, {"members": [member]}
            )
            if ok2:
                return True, detail2
            return False, f"{detail} / {detail2}"
        return True, detail

    async def _kick(
        self, event: AstrMessageEvent, group_id: str, member_openid: str
    ) -> tuple[bool, str]:
        return await self._qq_call(
            event,
            "POST",
            f"/v2/groups/{group_id}/batch_remove_members",
            {"member_openids": [member_openid]},
        )

    # ---------- 入群申请管理 ----------

    def _ensure_join_poller(self) -> None:
        if self._poll_task is not None and not self._poll_task.done():
            return
        try:
            self._poll_task = asyncio.create_task(self._join_poll_loop())
        except RuntimeError:
            self._poll_task = None

    async def _join_poll_loop(self) -> None:
        await asyncio.sleep(5)
        logger.info(
            f"[anti_ads] 入群申请轮询已启动（群数：{len(self._groups)}，"
            f"间隔 {max(int(self._cfg('join_poll_interval_seconds', 15)), 5)} 秒）"
        )
        while True:
            try:
                if self._cfg("join_guard_enabled", True):
                    await self._poll_join_requests()
            except asyncio.CancelledError:
                raise
            except Exception as exc:
                logger.error(f"[anti_ads] 轮询入群申请出错: {exc}", exc_info=True)
            interval = max(int(self._cfg("join_poll_interval_seconds", 15)), 5)
            await asyncio.sleep(interval)

    async def _poll_join_requests(self) -> None:
        groups = sorted(self._groups)
        if not groups:
            return
        async with self._join_lock:
            for group_id in groups:
                try:
                    await self._poll_group_join_requests(group_id)
                except Exception as exc:
                    logger.error(
                        f"[anti_ads] 处理入群申请出错 group={group_id}: {exc}"
                    )

    async def _poll_group_join_requests(self, group_id: str) -> None:
        cursor = ""
        for _ in range(3):
            path = f"/v2/groups/{group_id}/join_request_list?limit=50"
            if cursor:
                path += f"&cursor={quote(cursor)}"
            ok, detail = await self._qq_call(None, "GET", path)
            if not ok:
                if "11255" not in detail:
                    logger.warning(
                        f"[anti_ads] 拉取入群申请失败 group={group_id}: "
                        f"{detail[:200]}"
                    )
                return
            try:
                data = json.loads(detail or "{}")
            except Exception:
                logger.warning(
                    f"[anti_ads] 入群申请返回无法解析 group={group_id}"
                )
                return
            requests = data.get("list") or []
            for req in requests:
                if isinstance(req, dict):
                    await self._handle_join_request(group_id, req)
            next_cursor = str(data.get("next_cursor") or "")
            if not next_cursor or next_cursor == cursor:
                break
            cursor = next_cursor

    async def _handle_join_request(self, group_id: str, req: dict) -> None:
        member_openid = str(req.get("member_openid") or "").strip()
        if not member_openid:
            return
        kicked = self._kicked.get(f"{group_id}|{member_openid}")
        join_request_id = str(req.get("join_request_id") or "").strip()
        token_key = f"{group_id}|{member_openid}|{join_request_id}"
        now = time.time()
        last = self._join_attempted.get(token_key)
        if last and now - last < 300:
            return
        self._join_attempted[token_key] = now
        if len(self._join_attempted) > 500:
            oldest = sorted(
                self._join_attempted, key=self._join_attempted.get
            )[:100]
            for key in oldest:
                self._join_attempted.pop(key, None)

        if kicked:
            reject_reason = str(
                kicked.get("reject_reason")
                or "因为违规被踢出群聊，暂不接受再次入群。"
            )
            body: dict[str, Any] = {
                "op": "decline",
                "reject_reason": reject_reason,
            }
            action = "decline_join_request"
            result_text = "拒绝入群申请"
        else:
            reject_reason = ""
            body = {"op": "approve"}
            action = "approve_join_request"
            result_text = "同意入群申请"

        if join_request_id:
            body["join_request_id"] = join_request_id
        ok, detail = await self._qq_call(
            None,
            "POST",
            f"/v2/groups/{group_id}/approval_join_request/{member_openid}",
            body,
        )
        logger.info(
            f"[anti_ads] {result_text} group={group_id} "
            f"member={member_openid} name={req.get('username', '')} "
            f"ok={ok} reason={reject_reason} detail={detail[:200]}"
        )
        self._log_event(
            {
                "mode": "join_guard",
                "group_id": group_id,
                "sender_id": member_openid,
                "sender_name": str(
                    req.get("username") or (kicked or {}).get("sender_name") or ""
                ),
                "action": action,
                "action_ok": ok,
                "reject_reason": reject_reason,
                "action_detail": detail[:200],
            }
        )

    async def terminate(self) -> None:
        task = self._poll_task
        if task is not None and not task.done():
            task.cancel()
        self._poll_task = None

    # ---------- 识别 ----------

    @staticmethod
    def _parse_verdict(text: str) -> dict | None:
        if not text:
            return None
        cleaned = text.strip()
        cleaned = re.sub(r"^```(?:json)?\s*", "", cleaned)
        cleaned = re.sub(r"\s*```$", "", cleaned)
        match = re.search(r"\{[\s\S]*\}", cleaned)
        if not match:
            return None
        try:
            data = json.loads(match.group(0))
        except Exception:
            return None
        if not isinstance(data, dict):
            return None
        is_ad = data.get("is_ad")
        if isinstance(is_ad, str):
            is_ad = is_ad.strip().lower() in ("true", "1", "yes", "是")
        try:
            confidence = float(data.get("confidence", 0))
        except Exception:
            confidence = 0.0
        raw_types = data.get("violation_types")
        if isinstance(raw_types, str):
            raw_types = re.split(r"[，,、;；]+", raw_types)
        violation_types: list[str] = []
        if isinstance(raw_types, list):
            for item in raw_types:
                name = str(item).strip()
                if name in PRESET_VIOLATION_TYPE_SET and name not in violation_types:
                    violation_types.append(name)
        return {
            "is_ad": bool(is_ad),
            "category": str(data.get("category") or "").strip(),
            "violation_types": violation_types,
            "reason": str(data.get("reason") or ""),
            "confidence": confidence,
        }

    def _get_provider(self, event: AstrMessageEvent):
        provider_id = str(self._cfg("provider_id", "") or "").strip()
        try:
            if provider_id:
                provider = self.context.get_provider_by_id(provider_id)
                if provider is not None:
                    return provider
            return self.context.get_using_provider(event.unified_msg_origin)
        except Exception:
            logger.error("[anti_ads] 获取 LLM Provider 失败", exc_info=True)
            return None

    async def _ask_model(
        self,
        event: AstrMessageEvent,
        prompt: str,
        image_refs: list[str] | None,
        message_id: str,
    ) -> dict | None:
        provider = self._get_provider(event)
        if provider is None:
            logger.error("[anti_ads] 找不到可用的 LLM Provider，跳过识别")
            return None
        timeout_seconds = CLASSIFY_TIMEOUT_SECONDS
        try:
            response = await asyncio.wait_for(
                provider.text_chat(
                    prompt=prompt,
                    image_urls=image_refs or None,
                    contexts=[],
                ),
                timeout=timeout_seconds,
            )
        except asyncio.TimeoutError:
            logger.error(
                f"[anti_ads] 模型识别超时（>{timeout_seconds}s）msg={message_id}"
            )
            return None
        except Exception as exc:
            logger.error(f"[anti_ads] 模型识别异常: {exc}", exc_info=True)
            return None

        text = str(getattr(response, "completion_text", "") or "")
        verdict = self._parse_verdict(text)
        if verdict is None:
            logger.warning(
                f"[anti_ads] 模型返回无法解析(msg={message_id}): {text[:200]}"
            )
        return verdict

    async def _classify(
        self,
        event: AstrMessageEvent,
        images: list[Image],
        message_text: str,
        message_id: str,
    ) -> tuple[dict | None, list[bytes]]:
        refs: list[str] = []
        blobs: list[bytes] = []
        for image in images[:MAX_IMAGES_PER_MESSAGE]:
            try:
                b64 = await image.convert_to_base64()
            except Exception as exc:
                logger.warning(f"[anti_ads] 下载/读取图片失败: {exc}")
                continue
            if b64:
                refs.append("base64://" + b64)
                try:
                    blobs.append(base64.b64decode(b64))
                except Exception as exc:
                    logger.warning(f"[anti_ads] 图片数据解码失败: {exc}")
        if not refs:
            logger.warning(f"[anti_ads] 消息里没有可用图片(msg={message_id})")
            return None, blobs
        prompt = CLASSIFY_PROMPT
        if message_text:
            prompt += f"\n消息附带的文字：{message_text[:500]}"
        verdict = await self._ask_model(event, prompt, refs, message_id)
        return verdict, blobs

    async def _classify_text(
        self, event: AstrMessageEvent, message_text: str, message_id: str
    ) -> dict | None:
        prompt = TEXT_CLASSIFY_PROMPT.replace("{text}", message_text[:2000])
        return await self._ask_model(event, prompt, None, message_id)

    # ---------- 提示 ----------

    @staticmethod
    def _mute_error_hint(detail: str) -> str:
        if "40103004" in detail:
            return "对象是群主或管理员，不能禁言"
        if "40103011" in detail:
            return "QQ 开放平台后台未开启相关权限"
        return "请管理员检查机器人权限"

    @staticmethod
    def _kick_error_hint(detail: str) -> str:
        if "40103011" in detail:
            return "QQ 开放平台后台未开启「移除群成员」权限，请群主到开放平台给机器人开启"
        if "40103012" in detail:
            return "群主还没在手机 QQ 的群设置里授权机器人「移除成员」权限"
        if "11253" in detail:
            return "这个机器人没有「批量移除群成员」接口权限（平台白名单能力）"
        return "请群主检查机器人的「移除群成员」权限"

    @staticmethod
    def _violation_types(
        message_text: str, images: list[Image], category: str
    ) -> list[str]:
        types: list[str] = []
        if message_text and URL_PATTERN.search(message_text):
            types.append("外链网址")
        if category == "外链引流" and "外链网址" not in types:
            types.append("外链网址")
        if images:
            types.append("图片广告")
        if message_text and not images:
            types.append("文字广告")
        return types or ["其他引流广告"]

    @staticmethod
    def _fmt_duration(seconds: int) -> str:
        if seconds >= 86400 and seconds % 86400 == 0:
            return f"{seconds // 86400} 天"
        if seconds >= 3600 and seconds % 3600 == 0:
            return f"{seconds // 3600} 小时"
        if seconds >= 60 and seconds % 60 == 0:
            return f"{seconds // 60} 分钟"
        return f"{seconds} 秒"

    async def _send_notice(
        self, event: AstrMessageEvent, member_openid: str, text: str
    ) -> bool:
        try:
            # QQ 官方群聊里 @ 用户必须用 markdown 消息发送，
            # 纯文本消息里的 <qqbot-at-user .../> 标签会被原样显示。
            chain = MessageChain(
                chain=[At(qq=member_openid), Plain("\n" + text)],
                use_markdown_=True,
            )
            await event.send(chain)
            return True
        except Exception as exc:
            logger.error(f"[anti_ads] 发送提示消息失败: {exc}", exc_info=True)
            return False

    # ---------- 主处理 ----------

    @filter.event_message_type(filter.EventMessageType.GROUP_MESSAGE)
    async def on_group_message(self, event: AstrMessageEvent):
        if not self._cfg("enabled", True):
            return
        if event.get_platform_name() != "qq_official":
            return

        components = event.get_messages() or []
        images = [comp for comp in components if isinstance(comp, Image)]
        message_text = "".join(
            str(getattr(comp, "text", "") or "")
            for comp in components
            if isinstance(comp, Plain)
        ).strip()

        group_id = str(event.get_group_id() or "").strip()
        sender_id = str(event.get_sender_id() or "").strip()
        message_id = str(
            getattr(event.message_obj, "message_id", "") or ""
        ).strip()
        if not group_id or not sender_id or not message_id:
            logger.warning("[anti_ads] 群消息缺少群/发送者/消息 ID，跳过")
            return
        self._remember_group(group_id)
        self._ensure_join_poller()
        if self._is_duplicate(message_id):
            return

        image_blobs: list[bytes] = []
        if images:
            verdict, image_blobs = await self._classify(
                event, images, message_text, message_id
            )
        elif (
            self._cfg("text_detect", True)
            and message_text
            and SUSPECT_TEXT.search(message_text)
        ):
            verdict = await self._classify_text(
                event, message_text, message_id
            )
        else:
            return
        if not verdict:
            return

        reason = (
            str(verdict.get("reason") or "疑似引流广告")
            .strip()
            .replace("\n", " ")[:100]
        )
        confidence = float(verdict.get("confidence") or 0.0)
        category = str(verdict.get("category") or "").strip()
        public_reason = CATEGORY_LABELS.get(category, DEFAULT_PUBLIC_REASON)
        model_types = verdict.get("violation_types")
        if isinstance(model_types, list) and model_types:
            violation_types = [
                t for t in model_types if t in PRESET_VIOLATION_TYPE_SET
            ]
        else:
            violation_types = self._violation_types(
                message_text, images, category
            )
        violation_type_text = (
            "，".join(violation_types) if violation_types else "其他引流广告"
        )
        if not verdict.get("is_ad"):
            logger.info(
                f"[anti_ads] 非引流(msg={message_id}): "
                f"{reason} (置信度 {confidence:.2f})"
            )
            return
        min_confidence = float(self._cfg("min_confidence", 0.7))
        if confidence < min_confidence:
            logger.info(
                f"[anti_ads] 疑似引流但置信度不足(msg={message_id}): "
                f"{reason} ({confidence:.2f} < {min_confidence})"
            )
            return

        sender_name = str(event.get_sender_name() or "")
        base_record = {
            "group_id": group_id,
            "sender_id": sender_id,
            "sender_name": sender_name,
            "message_id": message_id,
            "category": category,
            "violation_types": violation_types,
            "reason": reason,
            "confidence": confidence,
        }
        if not images:
            base_record["text"] = message_text[:200]

        if bool(self._cfg("dry_run", True)):
            record = {"mode": "dry_run", **base_record}
            ev_dir = self._save_evidence(
                group_id=group_id,
                sender_id=sender_id,
                sender_name=sender_name,
                message_id=message_id,
                message_text=message_text,
                image_blobs=image_blobs,
                reason=reason,
                confidence=confidence,
                record=record,
            )
            if ev_dir:
                record["evidence_dir"] = ev_dir
            self._log_event(record)
            logger.info(
                f"[anti_ads][试运行] 命中引流 group={group_id} "
                f"sender={sender_id} reason={reason} conf={confidence:.2f} "
                f"evidence={bool(ev_dir)}"
            )
            return

        window_hours = max(float(self._cfg("window_hours", 720)), 0.05)
        first_mute_seconds = max(
            int(self._cfg("first_mute_seconds", 3600)), 60
        )
        second_mute_seconds = max(
            int(self._cfg("second_mute_seconds", 86400)), 60
        )
        ladder_total = 3

        key = f"{group_id}|{sender_id}"
        hits = await self._register_hit(key, window_hours * 3600)
        triggered = True

        if hits == 1:
            next_penalty = f"禁言 {self._fmt_duration(second_mute_seconds)}"
        elif hits == 2:
            next_penalty = "移出群聊"
        else:
            next_penalty = "无"

        record = {
            "mode": "live",
            **base_record,
            "hits": hits,
            "triggered": triggered,
        }

        # 第 1、2 次违规：先禁言，再 @ 提示，再撤回原消息
        mute_ok = False
        if hits in (1, 2):
            mute_seconds = (
                first_mute_seconds if hits == 1 else second_mute_seconds
            )
            record["action"] = f"mute:{mute_seconds}"
            mute_ok, detail = await self._mute(
                event, group_id, sender_id, mute_seconds
            )
            record["action_ok"] = mute_ok
            record["action_detail"] = detail[:200]

        if hits >= ladder_total:
            current_penalty = "移出群聊"
        elif hits == 1:
            current_penalty = f"禁言 {self._fmt_duration(first_mute_seconds)}"
        else:
            current_penalty = f"禁言 {self._fmt_duration(second_mute_seconds)}"
        if hits < ladder_total and not mute_ok:
            current_penalty += f"（执行失败：{self._mute_error_hint(detail)}）"

        notice_lines = [
            f"违规理由：{public_reason}",
            f"违规类型：{violation_type_text}",
            f"本次处罚：{current_penalty}",
        ]
        if hits < ladder_total:
            notice_lines.append(f"下次处罚：{next_penalty}")
        notice = "\n".join(notice_lines)
        if self._cfg("notify_hit", True):
            await self._send_notice(event, sender_id, notice)

        recall_ok, recall_detail = await self._recall(
            event, group_id, message_id
        )
        record["recall_ok"] = recall_ok
        record["recall_detail"] = recall_detail[:200]

        # 第 3 次及以后：@ 提示并撤回后移出群聊
        if hits >= ladder_total:
            kick_ok, kick_detail = await self._kick(
                event, group_id, sender_id
            )
            if kick_ok:
                self._remember_kicked(
                    group_id, sender_id, sender_name, public_reason
                )
                await self._reset_hits(key)
            else:
                logger.error(
                    f"[anti_ads] 移出群聊失败 sender={sender_id}: {kick_detail}"
                )
                hint = self._kick_error_hint(kick_detail)
                try:
                    await event.send(
                        MessageChain(
                            chain=[Plain(f"移出群聊失败：{hint}。")],
                            use_markdown_=False,
                        )
                    )
                except Exception as exc:
                    logger.error(f"[anti_ads] 发送移出失败提示出错: {exc}")
            record["action"] = "kick"
            record["action_ok"] = kick_ok
            record["action_detail"] = kick_detail[:200]

        # 已按引流处理，阻止后续插件/LLM 继续回复这条广告消息
        event.stop_event()

        ev_dir = self._save_evidence(
            group_id=group_id,
            sender_id=sender_id,
            sender_name=sender_name,
            message_id=message_id,
            message_text=message_text,
            image_blobs=image_blobs,
            reason=reason,
            confidence=confidence,
            record=record,
        )
        if ev_dir:
            record["evidence_dir"] = ev_dir
        self._log_event(record)
        logger.info(
            f"[anti_ads] 处理完成 group={group_id} sender={sender_id} "
            f"hits={hits} recall_ok={recall_ok} "
            f"action={record.get('action')} action_ok={record.get('action_ok')}"
        )
