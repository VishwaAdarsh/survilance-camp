(() => {
  "use strict";

  const MAX_PARTICIPANTS = 30;
  const SIGNALING_BROKER_URL = "wss://broker.emqx.io:8084/mqtt";
  const GRID_PROFILE = { width: 480, height: 270, fps: 1.5, quality: 0.68 };
  const FOCUS_PROFILE = { width: 1280, height: 720, fps: 10, quality: 0.82 };
  const IDLE_HEARTBEAT_MS = 4000;
  const DIFF_THRESHOLD = 1.2;
  const STALL_TIMEOUT_MS = 10000;
  const ZOMBIE_TIMEOUT_MS = 45000;
  const PING_INTERVAL_MS = 5000;
  const PONG_TIMEOUT_MS = 15000;
  const MAX_BUFFERED_BYTES = 256 * 1024;
  const MAX_AUTH_FAILURES = 5;
  const HOST_STORAGE_KEY = "sc_host_session";
  const HOST_HISTORY_KEY = "sc_session_history";

  const $ = (id) => document.getElementById(id);

  // Views
  const viewLanding = $("view-landing");
  const viewHost = $("view-host");
  const viewJoin = $("view-join");
  const btnBackHome = $("btn-back-home");

  // ICE settings
  const turnUrlInput = $("turn-url");
  const turnUserInput = $("turn-user");
  const turnPassInput = $("turn-pass");

  // Host state
  let hostMqtt = null;
  let hostCode = "";
  let hostPassword = "";
  let hostActive = false;
  let hostStartedAt = 0;
  let hostRequireApproval = true;
  let hostParticipants = new Map(); // clientId -> participant state
  let authFailures = new Map(); // clientId -> count
  let focusedPeerId = null;
  let hostBytesWindow = 0;
  let hostFramesWindow = 0;
  let hostSkippedWindow = 0;
  let hostTotalBytes = 0;
  let renderTimeAccumMs = 0;
  let renderSamples = 0;
  let lastTickAt = 0;
  let telemetryTimer = null;
  let wakeLock = null;
  let pendingKickPeerId = null;

  // Participant state
  let clientMqtt = null;
  let clientMqttReady = false;
  let clientId = "";
  let clientPc = null;
  let clientDc = null;
  let clientPendingIce = [];
  let localStream = null;
  let captureWorker = null;
  let clientWakeLock = null;
  let keepaliveTimer = null;
  let lastPongAt = 0;
  let activeProfile = { ...GRID_PROFILE };
  let isApproved = false;
  let userStopped = false;
  let reconnectTimer = null;
  let reconnectDelayMs = 1500;
  let lastJoinArgs = null;
  let lastThumb = null;
  let lastSentAt = 0;
  let connectStartedAt = 0;
  let connectAttemptTimer = null;
  let connectAttemptSeq = 0;
  let captureFrameFn = null;

  function showView(name) {
    viewLanding.classList.toggle("hidden", name !== "landing");
    viewHost.classList.toggle("hidden", name !== "host");
    viewJoin.classList.toggle("hidden", name !== "join");
    btnBackHome.classList.toggle("hidden", name === "landing");
  }

  function getIceConfig() {
    const iceServers = [
      { urls: "stun:stun.l.google.com:19302" },
      { urls: "stun:stun.cloudflare.com:3478" },
    ];
    const turnUrl = turnUrlInput.value.trim();
    if (turnUrl) {
      const entry = { urls: turnUrl };
      if (turnUserInput.value.trim()) entry.username = turnUserInput.value.trim();
      if (turnPassInput.value) entry.credential = turnPassInput.value;
      iceServers.push(entry);
    }
    return {
      iceServers,
      iceCandidatePoolSize: 4,
      bundlePolicy: "max-bundle",
      rtcpMuxPolicy: "require",
    };
  }

  function randomToken(len) {
    const chars = "ABCDEFGHJKLMNPQRSTUVWXYZ23456789";
    const bytes = new Uint8Array(len);
    crypto.getRandomValues(bytes);
    let out = "";
    for (let i = 0; i < len; i++) {
      out += chars[bytes[i] % chars.length];
    }
    return out;
  }

  function randomCode() {
    return `SC-${randomToken(6)}`;
  }

  function generatePassword() {
    return `${randomToken(4)}-${randomToken(4)}`;
  }

  function topicToHost(code) {
    return `sc/v2/${code.trim().toUpperCase()}/to-host`;
  }

  function topicToClient(code, id) {
    return `sc/v2/${code.trim().toUpperCase()}/to-client/${id}`;
  }

  function sendJson(dc, obj) {
    if (dc && dc.readyState === "open") {
      dc.send(JSON.stringify(obj));
    }
  }

  function formatDuration(ms) {
    const totalSec = Math.max(0, Math.floor(ms / 1000));
    const h = String(Math.floor(totalSec / 3600)).padStart(2, "0");
    const m = String(Math.floor((totalSec % 3600) / 60)).padStart(2, "0");
    const s = String(totalSec % 60).padStart(2, "0");
    return `${h}:${m}:${s}`;
  }

  function setMeter(elId, pct) {
    const el = $(elId);
    if (!el) return;
    const clamped = Math.max(0, Math.min(100, pct));
    el.style.width = `${clamped.toFixed(1)}%`;
    el.classList.remove("warn", "err");
    if (clamped >= 80) el.classList.add("err");
    else if (clamped >= 50) el.classList.add("warn");
  }

  // ---------------- WAKE LOCK (6-HOUR HOST & CLIENT) ----------------

  async function acquireHostWakeLock() {
    const el = $("host-wakelock");
    if (!("wakeLock" in navigator)) {
      el.textContent = "Unsupported";
      el.className = "pill pill-wait";
      return;
    }
    try {
      wakeLock = await navigator.wakeLock.request("screen");
      el.textContent = "Active";
      el.className = "pill pill-ok";
      wakeLock.addEventListener("release", () => {
        if (hostActive) {
          el.textContent = "Released";
          el.className = "pill pill-wait";
        }
      });
    } catch (_) {
      el.textContent = "Blocked";
      el.className = "pill pill-wait";
    }
  }

  function releaseHostWakeLock() {
    if (wakeLock) {
      try { wakeLock.release(); } catch (_) {}
      wakeLock = null;
    }
  }

  async function acquireClientWakeLock() {
    if (!("wakeLock" in navigator)) return;
    try {
      clientWakeLock = await navigator.wakeLock.request("screen");
    } catch (_) {}
  }

  function releaseClientWakeLock() {
    if (clientWakeLock) {
      try { clientWakeLock.release(); } catch (_) {}
      clientWakeLock = null;
    }
  }

  document.addEventListener("visibilitychange", () => {
    if (document.visibilityState === "visible") {
      if (hostActive) acquireHostWakeLock();
      if (hasLiveCaptureTrack() && !userStopped) acquireClientWakeLock();
    }
  });

  // ---------------- HOST SESSION PERSISTENCE ----------------

  function saveHostSessionState() {
    try {
      sessionStorage.setItem(
        HOST_STORAGE_KEY,
        JSON.stringify({
          code: hostCode,
          password: hostPassword,
          requireApproval: hostRequireApproval,
          startedAt: hostStartedAt,
        })
      );
    } catch (_) {}
  }

  function loadHostSessionState() {
    try {
      const raw = sessionStorage.getItem(HOST_STORAGE_KEY);
      if (!raw) return null;
      const parsed = JSON.parse(raw);
      if (parsed && typeof parsed.code === "string" && typeof parsed.password === "string") {
        return parsed;
      }
    } catch (_) {}
    return null;
  }

  function clearHostSessionState() {
    try {
      sessionStorage.removeItem(HOST_STORAGE_KEY);
    } catch (_) {}
  }

  // ---------------- SESSION HISTORY (LOCALSTORAGE) ----------------

  function loadSessionHistory() {
    try {
      const raw = localStorage.getItem(HOST_HISTORY_KEY);
      if (!raw) return [];
      const parsed = JSON.parse(raw);
      return Array.isArray(parsed) ? parsed : [];
    } catch (_) {
      return [];
    }
  }

  function saveSessionHistory(items) {
    try {
      localStorage.setItem(HOST_HISTORY_KEY, JSON.stringify(items.slice(0, 100)));
    } catch (_) {}
  }

  function upsertSessionHistory(code, patch) {
    const items = loadSessionHistory();
    const idx = items.findIndex((item) => item.code === code);
    if (idx >= 0) {
      items[idx] = { ...items[idx], ...patch };
    } else {
      items.unshift({
        code,
        startedAt: Date.now(),
        endedAt: null,
        durationMs: 0,
        peakPcs: 0,
        status: "Running",
        ...patch,
      });
    }
    saveSessionHistory(items);
    renderSessionHistory();
  }

  function formatDateTime(ts) {
    if (!ts) return "—";
    try {
      return new Date(ts).toLocaleString([], {
        month: "short",
        day: "2-digit",
        hour: "2-digit",
        minute: "2-digit",
        second: "2-digit",
      });
    } catch (_) {
      return "—";
    }
  }

  function renderSessionHistory() {
    const items = loadSessionHistory();
    const badge = $("history-total-badge");
    const emptyEl = $("history-empty");
    const wrapEl = $("history-table-wrap");
    const tbody = $("history-tbody");

    badge.textContent = `${items.length} ${items.length === 1 ? "Session" : "Sessions"}`;
    if (items.length === 0) {
      emptyEl.classList.remove("hidden");
      wrapEl.classList.add("hidden");
      tbody.innerHTML = "";
      return;
    }

    emptyEl.classList.add("hidden");
    wrapEl.classList.remove("hidden");
    tbody.innerHTML = "";

    for (const item of items) {
      const tr = document.createElement("tr");
      const dur = item.status === "Running"
        ? formatDuration(Date.now() - item.startedAt)
        : formatDuration(item.durationMs || 0);
      const pillClass = item.status === "Running" ? "pill-ok" : "pill-wait";
      tr.innerHTML = `
        <td class="mono">${escapeHtml(item.code || "")}</td>
        <td>${escapeHtml(formatDateTime(item.startedAt))}</td>
        <td>${escapeHtml(item.endedAt ? formatDateTime(item.endedAt) : "Active now")}</td>
        <td class="mono">${escapeHtml(dur)}</td>
        <td>${Number(item.peakPcs || 0)}</td>
        <td><span class="pill ${pillClass}">${escapeHtml(item.status || "Ended")}</span></td>
      `;
      tbody.appendChild(tr);
    }
  }

  // ---------------- HOST LOGIC ----------------

  function startHostSession(savedSession = null) {
    cleanupHost(false);
    showView("host");
    hostActive = true;

    if (savedSession && savedSession.code && savedSession.password) {
      hostCode = savedSession.code;
      hostPassword = savedSession.password;
      hostRequireApproval = Boolean(savedSession.requireApproval);
      hostStartedAt = Number(savedSession.startedAt) || Date.now();
      $("host-require-approval").checked = hostRequireApproval;
    } else {
      hostCode = randomCode();
      const customPass = $("host-password-input").value.trim();
      hostPassword = customPass || generatePassword();
      hostRequireApproval = $("host-require-approval").checked;
      hostStartedAt = Date.now();
      saveHostSessionState();
    }

    upsertSessionHistory(hostCode, {
      startedAt: hostStartedAt,
      endedAt: null,
      status: "Running",
    });

    $("host-session-code").textContent = hostCode;
    $("host-session-pass").textContent = hostPassword;
    $("host-status").textContent = "Connecting signaling...";
    $("host-status").className = "pill pill-wait";
    $("btn-copy-link").disabled = true;

    acquireHostWakeLock();

    hostMqtt = mqtt.connect(SIGNALING_BROKER_URL, {
      clientId: `sc-host-${hostCode}-${randomToken(4)}`,
      clean: true,
      reconnectPeriod: 2000,
      connectTimeout: 8000,
      keepalive: 20,
    });

    hostMqtt.on("connect", () => {
      if (!hostActive) return;
      hostMqtt.subscribe(topicToHost(hostCode), { qos: 0 }, (err) => {
        if (err) {
          $("host-status").textContent = "Signaling error";
          $("host-status").className = "pill pill-err";
          return;
        }
        $("host-status").textContent = "Secured (P2P Ready)";
        $("host-status").className = "pill pill-ok";
        $("btn-copy-link").disabled = false;
      });
    });

    hostMqtt.on("reconnect", () => {
      if (!hostActive) return;
      $("host-status").textContent = "Reconnecting signaling...";
      $("host-status").className = "pill pill-wait";
    });

    hostMqtt.on("error", () => {
      if (!hostActive) return;
      $("host-status").textContent = "Signaling error (retrying)";
      $("host-status").className = "pill pill-err";
    });

    hostMqtt.on("message", (_topic, payload) => {
      if (!hostActive) return;
      let msg = null;
      try {
        msg = JSON.parse(payload.toString());
      } catch (_) {
        return;
      }
      if (!msg || !msg.clientId) return;
      handleHostSignalingMessage(msg);
    });

    lastTickAt = performance.now();
    telemetryTimer = setInterval(updateTelemetryTick, 1000);
    updateTelemetryTick();
  }

  async function handleHostSignalingMessage(msg) {
    const cid = String(msg.clientId);

    if (msg.type === "offer" && msg.sdp) {
      if ((authFailures.get(cid) || 0) >= MAX_AUTH_FAILURES) {
        if (hostMqtt && hostMqtt.connected) {
          hostMqtt.publish(topicToClient(hostCode, cid), JSON.stringify({
            type: "rejected",
            reason: "Too many invalid password attempts.",
          }));
        }
        return;
      }

      // Replace stale connection if same clientId reconnects
      if (hostParticipants.has(cid)) {
        removeParticipant(cid);
      }

      if (hostParticipants.size >= MAX_PARTICIPANTS) {
        if (hostMqtt && hostMqtt.connected) {
          hostMqtt.publish(topicToClient(hostCode, cid), JSON.stringify({
            type: "rejected",
            reason: "Session is full (30 PCs max).",
          }));
        }
        return;
      }

      const pc = new RTCPeerConnection(getIceConfig());
      const pState = {
        peerId: cid,
        pc,
        dc: null,
        pendingIce: [],
        name: cid.slice(0, 14),
        authenticated: false,
        approved: false,
        stalled: false,
        decoding: false,
        frameCount: 0,
        lastFrameAt: 0,
        lastSeenAt: Date.now(),
        lastUrl: null,
        tileEl: null,
        imgEl: null,
        statsEl: null,
      };
      hostParticipants.set(cid, pState);

      pc.onicecandidate = (ev) => {
        if (ev.candidate && hostMqtt && hostMqtt.connected) {
          hostMqtt.publish(topicToClient(hostCode, cid), JSON.stringify({
            type: "ice",
            candidate: ev.candidate,
          }));
        }
      };

      pc.onconnectionstatechange = () => {
        if (pc.connectionState === "failed" || pc.connectionState === "closed") {
          removeParticipant(cid);
        }
      };

      pc.ondatachannel = (ev) => {
        const dc = ev.channel;
        dc.binaryType = "arraybuffer";
        pState.dc = dc;
        setupHostDataChannel(pState, dc);
      };

      try {
        await pc.setRemoteDescription(new RTCSessionDescription(msg.sdp));
        for (const cand of pState.pendingIce) {
          await pc.addIceCandidate(new RTCIceCandidate(cand));
        }
        pState.pendingIce = [];
        const answer = await pc.createAnswer();
        await pc.setLocalDescription(answer);
        if (hostMqtt && hostMqtt.connected) {
          hostMqtt.publish(topicToClient(hostCode, cid), JSON.stringify({
            type: "answer",
            sdp: pc.localDescription,
          }));
        }
      } catch (_) {
        removeParticipant(cid);
      }
      return;
    }

    if (msg.type === "ice" && msg.candidate) {
      const pState = hostParticipants.get(cid);
      if (!pState) return;
      if (pState.pc.remoteDescription) {
        try { await pState.pc.addIceCandidate(new RTCIceCandidate(msg.candidate)); } catch (_) {}
      } else {
        pState.pendingIce.push(msg.candidate);
      }
    }
  }

  function setupHostDataChannel(pState, dc) {
    dc.onmessage = (ev) => {
      pState.lastSeenAt = Date.now();
      const data = ev.data;

      if (data instanceof ArrayBuffer || ArrayBuffer.isView(data)) {
        if (!pState.authenticated || !pState.approved) return;
        if (pState.decoding) {
          hostSkippedWindow += 1;
          return;
        }

        const t0 = performance.now();
        const bytes = data instanceof ArrayBuffer ? data : data.buffer;
        hostBytesWindow += bytes.byteLength;
        hostTotalBytes += bytes.byteLength;
        hostFramesWindow += 1;
        pState.frameCount += 1;
        pState.lastFrameAt = Date.now();
        pState.stalled = false;

        const blob = new Blob([bytes], { type: "image/jpeg" });
        const url = URL.createObjectURL(blob);
        const oldUrl = pState.lastUrl;
        pState.lastUrl = url;

        ensureTile(pState);
        pState.decoding = true;
        pState.imgEl.onload = () => {
          pState.decoding = false;
          if (oldUrl) URL.revokeObjectURL(oldUrl);
        };
        pState.imgEl.onerror = () => {
          pState.decoding = false;
          if (oldUrl) URL.revokeObjectURL(oldUrl);
        };
        pState.imgEl.src = url;
        pState.statsEl.textContent = `#${pState.frameCount} · ${(bytes.byteLength / 1024).toFixed(0)} KB`;

        if (focusedPeerId === pState.peerId) {
          $("focus-img").src = url;
          $("focus-meta").textContent = `Frame #${pState.frameCount} (${(bytes.byteLength / 1024).toFixed(0)} KB)`;
        }

        renderTimeAccumMs += performance.now() - t0;
        renderSamples += 1;
        return;
      }

      if (typeof data === "string") {
        let msg = null;
        try { msg = JSON.parse(data); } catch (_) { return; }
        if (!msg || typeof msg !== "object") return;

        if (msg.type === "PING") {
          sendJson(dc, { type: "PONG", ts: msg.ts || Date.now() });
          return;
        }

        if (msg.type === "HELLO") {
          const candidatePass = typeof msg.password === "string" ? msg.password : "";
          if (candidatePass !== hostPassword) {
            const fails = (authFailures.get(pState.peerId) || 0) + 1;
            authFailures.set(pState.peerId, fails);
            sendJson(dc, { type: "REJECTED", reason: "Invalid session password.", fatal: true });
            setTimeout(() => removeParticipant(pState.peerId), 200);
            return;
          }

          authFailures.delete(pState.peerId);
          pState.authenticated = true;
          if (msg.name) pState.name = String(msg.name).slice(0, 40);

          if (!hostRequireApproval) {
            pState.approved = true;
            sendJson(dc, { type: "APPROVED", profile: GRID_PROFILE });
            ensureTile(pState);
          } else {
            sendJson(dc, { type: "AWAITING_APPROVAL" });
            renderApprovalQueue();
          }
        }
      }
    };

    dc.onclose = () => removeParticipant(pState.peerId);
    dc.onerror = () => removeParticipant(pState.peerId);
  }

  function updateTelemetryTick() {
    if (!hostActive) return;

    const perfNow = performance.now();
    const loopLagMs = Math.max(0, perfNow - lastTickAt - 1000);
    lastTickAt = perfNow;

    $("host-uptime").textContent = formatDuration(Date.now() - hostStartedAt);

    const now = Date.now();
    let approvedCount = 0;
    let liveCount = 0;
    let stalledCount = 0;
    let activeUrls = 0;
    const zombies = [];

    for (const p of hostParticipants.values()) {
      if (p.lastUrl) activeUrls += 1;
      if (p.lastSeenAt > 0 && (now - p.lastSeenAt) > ZOMBIE_TIMEOUT_MS) {
        zombies.push(p.peerId);
        continue;
      }
      if (!p.approved) continue;
      approvedCount += 1;
      const isStalled = p.lastFrameAt > 0 && (now - p.lastFrameAt) > STALL_TIMEOUT_MS;
      p.stalled = isStalled;
      if (isStalled) {
        stalledCount += 1;
        if (p.tileEl) p.tileEl.classList.add("stalled");
        if (p.statsEl) p.statsEl.textContent = `Stalled (${Math.round((now - p.lastFrameAt) / 1000)}s)`;
      } else {
        liveCount += 1;
        if (p.tileEl) p.tileEl.classList.remove("stalled");
      }
    }

    for (const zId of zombies) {
      removeParticipant(zId);
    }

    $("metric-pcs").textContent = `${approvedCount} / ${MAX_PARTICIPANTS}`;
    $("metric-pcs-sub").textContent = `${liveCount} live · ${stalledCount} stalled`;
    if (approvedCount > 0) {
      const hist = loadSessionHistory();
      const cur = hist.find((h) => h.code === hostCode);
      if (cur && approvedCount > (cur.peakPcs || 0)) {
        upsertSessionHistory(hostCode, { peakPcs: approvedCount });
      }
    }

    const kbps = hostBytesWindow / 1024;
    const mbps = (hostBytesWindow * 8) / (1024 * 1024);
    const totalMb = hostTotalBytes / (1024 * 1024);
    $("metric-bw").textContent = `${mbps.toFixed(2)} Mbps`;
    $("metric-bw-sub").textContent = `${kbps.toFixed(1)} KB/s · ${totalMb.toFixed(1)} MB total`;

    $("metric-fps").textContent = `${hostFramesWindow.toFixed(1)} fps`;
    $("metric-fps-sub").textContent = `${hostSkippedWindow} skipped (anti-lag)`;

    const avgRenderMs = renderSamples > 0 ? (renderTimeAccumMs / renderSamples) : 0;
    const cpuPct = Math.min(100, ((renderTimeAccumMs + loopLagMs) / 1000) * 100);
    $("metric-cpu").textContent = `${cpuPct.toFixed(1)}%`;
    $("metric-cpu-sub").textContent = `${avgRenderMs.toFixed(2)} ms/frame · ${loopLagMs.toFixed(0)} ms lag`;
    setMeter("bar-cpu", cpuPct);

    if (performance && performance.memory) {
      const usedMb = performance.memory.usedJSHeapSize / (1024 * 1024);
      const limitMb = performance.memory.jsHeapSizeLimit / (1024 * 1024);
      const memPct = (usedMb / limitMb) * 100;
      $("metric-mem").textContent = `${usedMb.toFixed(1)} MB`;
      $("metric-mem-sub").textContent = `Limit ${limitMb.toFixed(0)} MB · ${activeUrls} URLs`;
      setMeter("bar-mem", memPct);
    } else {
      $("metric-mem").textContent = "N/A";
      $("metric-mem-sub").textContent = `Active URLs: ${activeUrls}`;
      setMeter("bar-mem", 0);
    }

    hostBytesWindow = 0;
    hostFramesWindow = 0;
    hostSkippedWindow = 0;
    renderTimeAccumMs = 0;
    renderSamples = 0;

    applyGridFilters();
  }

  function applyGridFilters() {
    const query = $("filter-search").value.trim().toLowerCase();
    const statusFilter = $("filter-status").value;
    let visibleCount = 0;

    for (const p of hostParticipants.values()) {
      if (!p.tileEl) continue;
      const matchesName = !query || p.name.toLowerCase().includes(query);
      const matchesStatus =
        statusFilter === "all" ||
        (statusFilter === "live" && !p.stalled) ||
        (statusFilter === "stalled" && p.stalled);
      const show = matchesName && matchesStatus;
      p.tileEl.classList.toggle("hidden", !show);
      if (show) visibleCount += 1;
    }

    const hasTiles = [...hostParticipants.values()].some((p) => p.tileEl !== null);
    $("host-empty").classList.toggle("hidden", hasTiles && visibleCount > 0);
  }

  function ensureTile(pState) {
    if (pState.tileEl) return;
    $("host-empty").classList.add("hidden");

    const tile = document.createElement("div");
    tile.className = "tile";
    tile.innerHTML = `
      <img alt="${escapeHtml(pState.name)}" />
      <div class="tile-footer">
        <div class="tile-title-wrap">
          <span class="status-dot"></span>
          <span class="tile-name">${escapeHtml(pState.name)}</span>
        </div>
        <div class="tile-right">
          <span class="tile-stats">Connected</span>
          <button class="tile-kick-btn" type="button" title="Remove participant">✕</button>
        </div>
      </div>
    `;
    tile.addEventListener("click", () => openFocus(pState.peerId));
    tile.querySelector(".tile-kick-btn").addEventListener("click", (e) => {
      e.stopPropagation();
      openKickModal(pState.peerId);
    });

    pState.tileEl = tile;
    pState.imgEl = tile.querySelector("img");
    pState.statsEl = tile.querySelector(".tile-stats");
    $("host-grid").appendChild(tile);
    applyGridFilters();
  }

  function openKickModal(peerId) {
    const pState = hostParticipants.get(peerId);
    if (!pState) return;
    pendingKickPeerId = peerId;
    $("kick-target-name").textContent = pState.name;
    $("kick-reason-input").value = "";
    $("kick-modal").classList.remove("hidden");
    setTimeout(() => $("kick-reason-input").focus(), 30);
  }

  function closeKickModal() {
    pendingKickPeerId = null;
    $("kick-modal").classList.add("hidden");
  }

  function kickParticipant(peerId, reasonText = "Disconnected by Host.") {
    const pState = hostParticipants.get(peerId);
    if (!pState) return;
    const cleanReason = (reasonText || "").trim() || "Removed by Host.";
    sendJson(pState.dc, { type: "REJECTED", reason: `Removed by Host: ${cleanReason}`, fatal: true });
    setTimeout(() => removeParticipant(peerId), 100);
  }

  function removeParticipant(peerId) {
    const pState = hostParticipants.get(peerId);
    if (!pState) return;
    if (pState.lastUrl) URL.revokeObjectURL(pState.lastUrl);
    if (pState.dc) {
      try { pState.dc.close(); } catch (_) {}
    }
    if (pState.pc) {
      try { pState.pc.close(); } catch (_) {}
    }
    if (pState.tileEl) pState.tileEl.remove();
    hostParticipants.delete(peerId);
    if (focusedPeerId === peerId) closeFocus();
    renderApprovalQueue();
    applyGridFilters();
  }

  function renderApprovalQueue() {
    const pending = [...hostParticipants.values()].filter((p) => p.authenticated && !p.approved);
    const bar = $("approval-queue");
    const list = $("approval-list");
    $("approval-count").textContent = String(pending.length);
    list.innerHTML = "";
    bar.classList.toggle("hidden", pending.length === 0);

    for (const p of pending) {
      const item = document.createElement("div");
      item.className = "approval-item";
      const label = document.createElement("span");
      label.textContent = p.name;

      const btnOk = document.createElement("button");
      btnOk.className = "btn btn-primary btn-sm";
      btnOk.textContent = "Approve";
      btnOk.onclick = () => approveParticipant(p);

      const btnNo = document.createElement("button");
      btnNo.className = "btn btn-danger btn-sm";
      btnNo.textContent = "Reject";
      btnNo.onclick = () => kickParticipant(p.peerId, "Approval declined by Host.");

      item.append(label, btnOk, btnNo);
      list.appendChild(item);
    }
  }

  function approveParticipant(p) {
    p.approved = true;
    sendJson(p.dc, { type: "APPROVED", profile: GRID_PROFILE });
    ensureTile(p);
    renderApprovalQueue();
  }

  function openFocus(peerId) {
    const pState = hostParticipants.get(peerId);
    if (!pState) return;
    focusedPeerId = peerId;
    $("focus-title").textContent = pState.name;
    $("focus-meta").textContent = "Requesting HD stream...";
    if (pState.lastUrl) $("focus-img").src = pState.lastUrl;
    $("focus-modal").classList.remove("hidden");
    sendJson(pState.dc, { type: "SET_PROFILE", profile: FOCUS_PROFILE });
  }

  function closeFocus() {
    if (focusedPeerId) {
      const pState = hostParticipants.get(focusedPeerId);
      if (pState) {
        sendJson(pState.dc, { type: "SET_PROFILE", profile: GRID_PROFILE });
      }
      focusedPeerId = null;
    }
    $("focus-modal").classList.add("hidden");
  }

  function cleanupHost(clearStorage = true) {
    const wasActive = hostActive;
    const endedCode = hostCode;
    const startedAt = hostStartedAt;
    hostActive = false;
    if (clearStorage) {
      clearHostSessionState();
      if (wasActive && endedCode) {
        const now = Date.now();
        upsertSessionHistory(endedCode, {
          endedAt: now,
          durationMs: Math.max(0, now - startedAt),
          status: "Ended",
        });
      }
    }
    closeKickModal();
    closeFocus();
    releaseHostWakeLock();
    if (telemetryTimer) {
      clearInterval(telemetryTimer);
      telemetryTimer = null;
    }
    for (const p of hostParticipants.values()) {
      if (p.lastUrl) URL.revokeObjectURL(p.lastUrl);
      try { if (p.dc) p.dc.close(); } catch (_) {}
      try { if (p.pc) p.pc.close(); } catch (_) {}
      if (p.tileEl) p.tileEl.remove();
    }
    hostParticipants.clear();
    authFailures.clear();
    hostBytesWindow = 0;
    hostFramesWindow = 0;
    hostSkippedWindow = 0;
    hostTotalBytes = 0;
    $("host-empty").classList.remove("hidden");
    $("approval-queue").classList.add("hidden");
    if (hostMqtt) {
      try { hostMqtt.end(true); } catch (_) {}
      hostMqtt = null;
    }
  }

  // ---------------- PARTICIPANT LOGIC ----------------

  async function startParticipantShare() {
    const code = $("join-code").value.trim().toUpperCase();
    const password = $("join-password").value.trim();
    const name = $("join-name").value.trim() || "Participant";
    const consent = $("join-consent").checked;

    if (!code) {
      setJoinStatus("err", "Missing Session Code", "Please enter the Host's session code.");
      return;
    }
    if (!password) {
      setJoinStatus("err", "Missing Password", "Please enter the session password from your Host.");
      return;
    }
    if (!consent) {
      setJoinStatus("err", "Consent Required", "Please confirm the consent checkbox before sharing.");
      return;
    }
    if (!navigator.mediaDevices || !navigator.mediaDevices.getDisplayMedia) {
      setJoinStatus(
        "err",
        "HTTPS Required",
        "Browser screen capture requires HTTPS or localhost. Open this page over HTTPS."
      );
      return;
    }

    userStopped = false;
    reconnectDelayMs = 1500;
    lastJoinArgs = { code, password, name };
    $("btn-start-share").disabled = true;
    setJoinStatus("wait", "Select Screen...", "Pre-warming signaling while you choose a screen...");

    prewarmClientSignaling(code);

    try {
      localStream = await navigator.mediaDevices.getDisplayMedia({
        video: { frameRate: { ideal: 15, max: 15 } },
        audio: false,
      });
    } catch (err) {
      $("btn-start-share").disabled = false;
      setJoinStatus("err", "Capture Cancelled", err.message || "Screen share permission was denied.");
      return;
    }

    acquireClientWakeLock();

    const preview = $("local-preview");
    preview.srcObject = localStream;
    preview.classList.remove("hidden");
    $("btn-stop-share").classList.remove("hidden");

    const track = localStream.getVideoTracks()[0];
    if (track) {
      track.addEventListener("ended", () => stopParticipantShare("Screen sharing stopped from browser bar.", true));
    }

    connectStartedAt = performance.now();
    connectParticipantPeer();
  }

  function prewarmClientSignaling(code) {
    if (!code) return;
    if (clientMqtt && clientMqttReady) return;
    if (clientMqtt) return;

    clientId = `pc-${randomToken(8)}`;
    clientMqttReady = false;
    clientMqtt = mqtt.connect(SIGNALING_BROKER_URL, {
      clientId: `sc-client-${clientId}`,
      clean: true,
      reconnectPeriod: 2000,
      connectTimeout: 8000,
      keepalive: 20,
    });

    clientMqtt.on("connect", () => {
      const targetCode = (lastJoinArgs && lastJoinArgs.code) || $("join-code").value.trim().toUpperCase();
      if (!targetCode) return;
      clientMqtt.subscribe(topicToClient(targetCode, clientId), { qos: 0 }, (err) => {
        if (!err) {
          clientMqttReady = true;
          if (hasLiveCaptureTrack() && !userStopped && (!clientDc || clientDc.readyState !== "open")) {
            openDataChannelToHost();
          }
        }
      });
    });

    clientMqtt.on("message", async (_topic, payload) => {
      let msg = null;
      try { msg = JSON.parse(payload.toString()); } catch (_) { return; }
      if (!msg) return;

      if (msg.type === "rejected") {
        stopParticipantShare(msg.reason || "Rejected by Host.", true);
        return;
      }
      if (!clientPc) return;

      if (msg.type === "answer" && msg.sdp) {
        try {
          await clientPc.setRemoteDescription(new RTCSessionDescription(msg.sdp));
          for (const cand of clientPendingIce) {
            await clientPc.addIceCandidate(new RTCIceCandidate(cand));
          }
          clientPendingIce = [];
        } catch (_) {}
      } else if (msg.type === "ice" && msg.candidate) {
        if (clientPc.remoteDescription) {
          try { await clientPc.addIceCandidate(new RTCIceCandidate(msg.candidate)); } catch (_) {}
        } else {
          clientPendingIce.push(msg.candidate);
        }
      }
    });
  }

  function hasLiveCaptureTrack() {
    return Boolean(localStream && localStream.getVideoTracks().some((t) => t.readyState === "live"));
  }

  async function openDataChannelToHost() {
    if (userStopped || !lastJoinArgs || !hasLiveCaptureTrack() || !clientMqttReady || !clientMqtt) return;
    const myAttempt = ++connectAttemptSeq;
    const { code, password, name } = lastJoinArgs;

    if (connectAttemptTimer) {
      clearTimeout(connectAttemptTimer);
      connectAttemptTimer = null;
    }
    if (clientDc) {
      try { clientDc.close(); } catch (_) {}
      clientDc = null;
    }
    if (clientPc) {
      try { clientPc.close(); } catch (_) {}
      clientPc = null;
    }
    clientPendingIce = [];

    setJoinStatus("wait", "Connecting P2P...", "Negotiating direct WebRTC link with Host...");

    const pc = new RTCPeerConnection(getIceConfig());
    clientPc = pc;
    const dc = pc.createDataChannel("sc-stream", { ordered: true });
    dc.binaryType = "arraybuffer";
    clientDc = dc;

    let opened = false;
    connectAttemptTimer = setTimeout(() => {
      connectAttemptTimer = null;
      if (myAttempt !== connectAttemptSeq) return;
      if (!opened && !userStopped && hasLiveCaptureTrack()) {
        setJoinStatus("wait", "Retrying Fast...", "Host not responding yet, retrying handshake...");
        openDataChannelToHost();
      }
    }, 5000);

    pc.onicecandidate = (ev) => {
      if (myAttempt !== connectAttemptSeq) return;
      if (ev.candidate && clientMqtt && clientMqtt.connected) {
        clientMqtt.publish(topicToHost(code), JSON.stringify({
          type: "ice",
          clientId,
          candidate: ev.candidate,
        }));
      }
    };

    pc.onconnectionstatechange = () => {
      if (myAttempt !== connectAttemptSeq) return;
      if (pc.connectionState === "failed" || pc.connectionState === "disconnected") {
        scheduleParticipantReconnect("WebRTC link interrupted. Reconnecting...");
      }
    };

    dc.onopen = () => {
      if (myAttempt !== connectAttemptSeq) {
        try { dc.close(); } catch (_) {}
        return;
      }
      opened = true;
      if (connectAttemptTimer) {
        clearTimeout(connectAttemptTimer);
        connectAttemptTimer = null;
      }
      reconnectDelayMs = 1500;
      lastPongAt = Date.now();
      setJoinStatus("wait", "Authenticating...", "Link open. Verifying session password...");
      sendJson(dc, { type: "HELLO", name, password });

      if (keepaliveTimer) clearInterval(keepaliveTimer);
      keepaliveTimer = setInterval(() => {
        if (myAttempt !== connectAttemptSeq || dc.readyState !== "open") return;
        if (Date.now() - lastPongAt > PONG_TIMEOUT_MS) {
          scheduleParticipantReconnect("Host heartbeat timeout. Reconnecting...");
          return;
        }
        sendJson(dc, { type: "PING", ts: Date.now() });
      }, PING_INTERVAL_MS);
    };

    dc.onmessage = (ev) => {
      if (myAttempt !== connectAttemptSeq) return;
      if (typeof ev.data !== "string") return;
      let msg = null;
      try { msg = JSON.parse(ev.data); } catch (_) { return; }
      if (!msg || typeof msg !== "object") return;

      lastPongAt = Date.now();
      if (msg.type === "PONG") return;

      if (msg.type === "AWAITING_APPROVAL") {
        setJoinStatus("wait", "Awaiting Host Approval", "Authenticated. Waiting for Host to approve...");
      } else if (msg.type === "APPROVED") {
        isApproved = true;
        activeProfile = msg.profile || { ...GRID_PROFILE };
        const sec = connectStartedAt ? ((performance.now() - connectStartedAt) / 1000).toFixed(1) : "0.0";
        setJoinStatus("ok", "Sharing Live", `Connected in ${sec}s · ${activeProfile.width}×${activeProfile.height} @ ${activeProfile.fps} FPS`);
        startCaptureLoop();
        if (captureFrameFn) captureFrameFn();
      } else if (msg.type === "SET_PROFILE" && msg.profile) {
        activeProfile = msg.profile;
        setJoinStatus("ok", "Sharing Live", `Encrypted stream (${activeProfile.width}×${activeProfile.height} @ ${activeProfile.fps} FPS)`);
        lastThumb = null;
        restartWorkerInterval();
        if (captureFrameFn) captureFrameFn();
      } else if (msg.type === "REJECTED") {
        stopParticipantShare(msg.reason || "Rejected by Host.", Boolean(msg.fatal));
      }
    };

    dc.onclose = () => {
      if (myAttempt !== connectAttemptSeq) return;
      scheduleParticipantReconnect("Connection dropped. Reconnecting...");
    };

    dc.onerror = () => {
      if (myAttempt !== connectAttemptSeq) return;
      scheduleParticipantReconnect("Connection error. Reconnecting...");
    };

    try {
      const offer = await pc.createOffer();
      await pc.setLocalDescription(offer);
      if (myAttempt === connectAttemptSeq && clientMqtt && clientMqtt.connected) {
        clientMqtt.publish(topicToHost(code), JSON.stringify({
          type: "offer",
          clientId,
          sdp: pc.localDescription,
        }));
      }
    } catch (_) {
      scheduleParticipantReconnect("Offer failed. Retrying...");
    }
  }

  function connectParticipantPeer() {
    if (userStopped || !lastJoinArgs || !hasLiveCaptureTrack()) return;
    if (keepaliveTimer) {
      clearInterval(keepaliveTimer);
      keepaliveTimer = null;
    }

    setJoinStatus("wait", "Connecting to Host...", "Establishing encrypted peer-to-peer WebRTC link.");

    if (clientMqtt && clientMqttReady) {
      openDataChannelToHost();
    } else {
      prewarmClientSignaling(lastJoinArgs.code);
    }
  }

  function scheduleParticipantReconnect(reasonText) {
    isApproved = false;
    if (keepaliveTimer) {
      clearInterval(keepaliveTimer);
      keepaliveTimer = null;
    }
    if (userStopped || !hasLiveCaptureTrack()) {
      stopParticipantShare(reasonText, true);
      return;
    }
    if (reconnectTimer) return;
    const delay = reconnectDelayMs;
    reconnectDelayMs = Math.min(10000, Math.round(reconnectDelayMs * 1.5));
    setJoinStatus("wait", "Reconnecting...", `${reasonText} (${Math.round(delay / 1000)}s)`);
    reconnectTimer = setTimeout(() => {
      reconnectTimer = null;
      connectParticipantPeer();
    }, delay);
  }

  function startCaptureLoop() {
    if (captureWorker) return;

    const canvas = document.createElement("canvas");
    const ctx = canvas.getContext("2d", { willReadFrequently: false });
    const thumbCanvas = document.createElement("canvas");
    thumbCanvas.width = 16;
    thumbCanvas.height = 9;
    const thumbCtx = thumbCanvas.getContext("2d", { willReadFrequently: true });
    const video = $("local-preview");

    const workerCode = `
      let timer = null;
      self.onmessage = (e) => {
        if (e.data.cmd === "start") {
          if (timer) clearInterval(timer);
          timer = setInterval(() => self.postMessage("tick"), e.data.intervalMs);
        } else if (e.data.cmd === "stop") {
          if (timer) clearInterval(timer);
          timer = null;
        }
      };
    `;
    const workerBlob = new Blob([workerCode], { type: "application/javascript" });
    const workerUrl = URL.createObjectURL(workerBlob);
    captureWorker = new Worker(workerUrl);
    URL.revokeObjectURL(workerUrl);

    captureFrameFn = () => {
      if (!isApproved || !clientDc || clientDc.readyState !== "open" || video.readyState < 2) return;
      if (clientDc.bufferedAmount > MAX_BUFFERED_BYTES) return;

      const now = performance.now();
      thumbCtx.drawImage(video, 0, 0, 16, 9);
      const pixels = thumbCtx.getImageData(0, 0, 16, 9).data;
      const changed = hasMaterialChange(pixels);

      if (!changed && now - lastSentAt < IDLE_HEARTBEAT_MS) return;

      const vw = video.videoWidth || 1280;
      const vh = video.videoHeight || 720;
      const scale = Math.min(activeProfile.width / vw, activeProfile.height / vh, 1);
      const outW = Math.max(16, Math.round(vw * scale));
      const outH = Math.max(16, Math.round(vh * scale));

      canvas.width = outW;
      canvas.height = outH;
      ctx.drawImage(video, 0, 0, outW, outH);

      canvas.toBlob(
        async (blob) => {
          if (!blob || !clientDc || clientDc.readyState !== "open") return;
          const buf = await blob.arrayBuffer();
          clientDc.send(buf);
          lastSentAt = performance.now();
        },
        "image/jpeg",
        activeProfile.quality
      );
    };

    captureWorker.onmessage = captureFrameFn;

    restartWorkerInterval();
  }

  function restartWorkerInterval() {
    if (!captureWorker) return;
    const intervalMs = Math.max(80, Math.round(1000 / Math.max(0.5, activeProfile.fps)));
    captureWorker.postMessage({ cmd: "start", intervalMs });
  }

  function hasMaterialChange(rgba) {
    const luma = new Uint8Array(16 * 9);
    for (let i = 0, j = 0; i < rgba.length; i += 4, j++) {
      luma[j] = (rgba[i] * 77 + rgba[i + 1] * 150 + rgba[i + 2] * 29) >> 8;
    }
    if (!lastThumb) {
      lastThumb = luma;
      return true;
    }
    let diff = 0;
    for (let i = 0; i < luma.length; i++) {
      diff += Math.abs(luma[i] - lastThumb[i]);
    }
    if (diff / luma.length >= DIFF_THRESHOLD) {
      lastThumb = luma;
      return true;
    }
    return false;
  }

  function stopParticipantShare(reasonText = "Disconnected.", stopCapture = true) {
    userStopped = stopCapture;
    isApproved = false;
    lastThumb = null;
    connectAttemptSeq += 1;
    if (connectAttemptTimer) {
      clearTimeout(connectAttemptTimer);
      connectAttemptTimer = null;
    }
    if (keepaliveTimer) {
      clearInterval(keepaliveTimer);
      keepaliveTimer = null;
    }
    if (reconnectTimer) {
      clearTimeout(reconnectTimer);
      reconnectTimer = null;
    }
    if (captureWorker) {
      captureWorker.postMessage({ cmd: "stop" });
      captureWorker.terminate();
      captureWorker = null;
    }
    captureFrameFn = null;
    if (stopCapture) {
      releaseClientWakeLock();
      if (localStream) {
        for (const t of localStream.getTracks()) t.stop();
        localStream = null;
      }
      $("local-preview").srcObject = null;
      $("local-preview").classList.add("hidden");
      $("btn-stop-share").classList.add("hidden");
      $("btn-start-share").disabled = false;
      if (clientMqtt) {
        try { clientMqtt.end(true); } catch (_) {}
        clientMqtt = null;
        clientMqttReady = false;
      }
    }
    if (clientDc) {
      try { clientDc.close(); } catch (_) {}
      clientDc = null;
    }
    if (clientPc) {
      try { clientPc.close(); } catch (_) {}
      clientPc = null;
    }
    setJoinStatus("wait", "Stopped", reasonText);
  }

  function setJoinStatus(kind, title, detail) {
    $("join-status-box").classList.remove("hidden");
    const pill = $("join-status-pill");
    pill.textContent = title;
    pill.className = `pill pill-${kind}`;
    $("join-status-text").textContent = detail;
  }

  function escapeHtml(str) {
    return str.replace(/[&<>"']/g, (c) => ({
      "&": "&amp;", "<": "&lt;", ">": "&gt;", '"': "&quot;", "'": "&#39;"
    }[c]));
  }

  // ---------------- EVENTS & ROUTING ----------------

  $("btn-go-host").onclick = () => startHostSession(null);
  $("btn-go-join").onclick = () => {
    showView("join");
    const code = $("join-code").value.trim().toUpperCase();
    if (code) prewarmClientSignaling(code);
  };
  $("btn-back-home").onclick = () => {
    cleanupHost(true);
    stopParticipantShare("Returned home.", true);
    showView("landing");
  };
  $("btn-end-host").onclick = () => {
    cleanupHost(true);
    showView("landing");
  };
  $("host-require-approval").onchange = (e) => {
    hostRequireApproval = e.target.checked;
    if (hostActive) saveHostSessionState();
  };
  $("btn-approve-all").onclick = () => {
    for (const p of hostParticipants.values()) {
      if (p.authenticated && !p.approved) {
        approveParticipant(p);
      }
    }
  };
  $("filter-search").oninput = applyGridFilters;
  $("filter-status").onchange = applyGridFilters;
  $("grid-density").onchange = (e) => {
    const grid = $("host-grid");
    grid.classList.remove("cols-4", "cols-5", "cols-6");
    grid.classList.add(`cols-${e.target.value}`);
  };
  $("btn-copy-link").onclick = async () => {
    const url = new URL(window.location.href);
    url.searchParams.set("session", hostCode);
    const text = `Join Surveillance Camp:\nLink: ${url.toString()}\nSession Code: ${hostCode}\nPassword: ${hostPassword}`;
    await navigator.clipboard.writeText(text);
    const btn = $("btn-copy-link");
    btn.textContent = "Copied!";
    setTimeout(() => { btn.textContent = "Copy Join Info"; }, 1500);
  };
  $("btn-close-focus").onclick = closeFocus;
  $("btn-kick-focus").onclick = () => {
    if (focusedPeerId) openKickModal(focusedPeerId);
  };
  $("btn-cancel-kick").onclick = closeKickModal;
  $("btn-cancel-kick-x").onclick = closeKickModal;
  $("btn-confirm-kick").onclick = () => {
    if (!pendingKickPeerId) return;
    const reason = $("kick-reason-input").value.trim() || "Removed by Host.";
    const targetId = pendingKickPeerId;
    closeKickModal();
    kickParticipant(targetId, reason);
  };
  $("kick-reason-input").addEventListener("keydown", (e) => {
    if (e.key === "Enter") $("btn-confirm-kick").click();
  });
  $("btn-clear-history").onclick = () => {
    saveSessionHistory([]);
    renderSessionHistory();
  };
  $("btn-start-share").onclick = startParticipantShare;
  $("btn-stop-share").onclick = () => stopParticipantShare("Stopped by participant.", true);

  renderSessionHistory();

  window.addEventListener("beforeunload", () => {
    if (hostMqtt) {
      try { hostMqtt.end(true); } catch (_) {}
    }
  });

  // Auto-route if ?session=SC-XXXXXX is in URL, or restore active Host session on refresh
  const params = new URLSearchParams(window.location.search);
  const invited = params.get("session");
  if (invited) {
    const code = invited.toUpperCase();
    $("join-code").value = code;
    showView("join");
    prewarmClientSignaling(code);
  } else {
    const savedHost = loadHostSessionState();
    if (savedHost) {
      startHostSession(savedHost);
    } else {
      showView("landing");
    }
  }
})();
