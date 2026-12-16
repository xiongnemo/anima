/* Anima Browser WASM Playground Controller */
(() => {
  const root = document.documentElement;
  const isZh = (root.getAttribute('lang') || '').toLowerCase().startsWith('zh');

  const T = isZh ? {
    loading: '正在加载 Anima WASM（五核验证器 + VM）…',
    ready: '就绪 · 五核验证器 + VM 已在浏览器中加载',
    running: '正在验证与运行…',
    checking: '正在执行五核形式化验证…',
    formatting: '正在格式化…',
    linting: '正在静态检查…',
    docgen: '正在生成文档…',
    stopped: '已中止执行并重启 WASM 工作线程。',
    initErr: 'WASM 加载失败',
    passed: '通过',
    failed: '失败',
    verifiedAndRan: '适用的检查均通过 · 运行成功',
    verifiedOnly: '适用的检查均通过',
    verifyRejected: '形式化验证失败 · 已拒绝运行',
    errStage: '错误',
    formattedOk: '已按规范格式化代码',
    lintOk: 'Lint 检查完成',
    docOk: '文档生成完成',
    copiedLink: '已复制分享链接',
    shareLink: '分享链接',
    noOutput: '（无标准输出）',
    noDiags: '0 条诊断信息',
    noDoc: '点击「生成文档」以提取 ##! / ## 文档注释。',
    presets: [
      { id: 'escrow', label: '1. SPARK 契约：托管账户守恒' },
      { id: 'fail_closed', label: '2. 失败即拒绝：除零反例演示' },
      { id: 'bridge', label: '3. FSP / LTS：单行道桥并发安全' },
      { id: 'workflow', label: '4. Petri / WF-Net：并发结算工作流' },
      { id: 'alloy', label: '5. Alloy 关系模型：无环文件系统' },
      { id: 'protocol', label: '6. 分布式 BMC：两阶段提交（2PC）' },
      { id: 'stdin_cli', label: '7. 交互式 Stdin + 多行 f-string' },
      { id: 'settlement', label: '8. 五核联合：订单结算' }
    ]
  } : {
    loading: 'Loading Anima WASM (5 verification kernels + VM)…',
    ready: 'Ready · 5 verification kernels + VM loaded in browser',
    running: 'Verifying and running…',
    checking: 'Running 5-kernel formal verification…',
    formatting: 'Formatting…',
    linting: 'Running linter…',
    docgen: 'Generating docs…',
    stopped: 'Execution cancelled and WASM worker restarted.',
    initErr: 'Failed to load WASM',
    passed: 'PASS',
    failed: 'FAIL',
    verifiedAndRan: 'Applicable checks passed · Executed cleanly',
    verifiedOnly: 'Applicable checks passed',
    verifyRejected: 'Verification failed · Execution refused',
    errStage: 'Error',
    formattedOk: 'Formatted source canonically',
    lintOk: 'Lint completed',
    docOk: 'Documentation generated',
    copiedLink: 'Share link copied',
    shareLink: 'Share',
    noOutput: '(no stdout)',
    noDiags: '0 diagnostics',
    noDoc: 'Click "Doc" to extract ##! / ## documentation comments.',
    presets: [
      { id: 'escrow', label: '1. SPARK Contracts: Escrow Conservation' },
      { id: 'fail_closed', label: '2. Fail-Closed Demo: Division by Zero' },
      { id: 'bridge', label: '3. FSP / LTS: Single-Lane Bridge' },
      { id: 'workflow', label: '4. Petri / WF-Net: Settlement Workflow' },
      { id: 'alloy', label: '5. Alloy Model: Acyclic Filesystem' },
      { id: 'protocol', label: '6. Distributed BMC: Two-Phase Commit (2PC)' },
      { id: 'stdin_cli', label: '7. Interactive Stdin + Multiline f-string' },
      { id: 'settlement', label: '8. All Five Kernels: Order Settlement' }
    ]
  };

  const PRESET_SOURCES = {
    escrow: {
      code: `##! Escrow account verified by SPARK + AnimaSMT.
##! Try breaking the postcondition (e.g. change \`+ amt\` to \`+ 1\`)
##! and watch Anima refuse to run before executing a single line.

## Refined monetary amount in cents (0..1,000,000).
type Money = int[0..1_000_000]

## Account entity with spendable balance and escrowed funds.
entity Account:
    balance: Money
    escrow: Money
    invariant: balance + escrow <= 1_000_000

## Lock \`amt\` from \`balance\` into \`escrow\`, proving total funds are conserved.
def lock_funds(mut acc: Account, amt: int[1..10_000]) -> bool:
    ensures: acc.balance + acc.escrow == old(acc.balance) + old(acc.escrow)
    if acc.balance >= amt:
        acc.balance = acc.balance - amt
        acc.escrow = acc.escrow + amt
        return True
    return False

## Entrypoint demonstrating verified state transitions.
def main() -> int:
    acc = Account(balance=5000, escrow=0)
    ok = lock_funds(mut acc, 1200)
    print(f"locked={ok} balance={acc.balance} escrow={acc.escrow} total={acc.balance + acc.escrow}")
    return 0
`,
      stdin: ''
    },
    fail_closed: {
      code: `##! Fail-closed verification demo:
##! \`unsafe_div\` does NOT prove \`b != 0\`, so Anima refuses to run it.
##! Fix it by adding \`requires: b != 0\` (or changing \`b: int\` to \`b: int[1..1000]\`),
##! then click Run again!

## Intentionally missing precondition on divisor \`b\`.
def unsafe_div(a: int[0..1000], b: int) -> int:
    return a / b

def main() -> int:
    print(f"result = {unsafe_div(100, 5)}")
    return 0
`,
      stdin: ''
    },
    bridge: {
      code: `##! Single-lane bridge concurrency model verified by FSP / LTSA.
##! Proves mutual exclusion (red and blue cars never share the bridge),
##! deadlock freedom, progress, and LTL response across all interleavings.

## Red car crossing left-to-right.
machine RedCar:
    state Idle:
        on red_enter -> OnBridge
    state OnBridge:
        on red_exit -> Idle

## Blue car crossing right-to-left.
machine BlueCar:
    state Idle:
        on blue_enter -> OnBridge
    state OnBridge:
        on blue_exit -> Idle

## Safety property forbidding opposing cars on the bridge simultaneously.
property OneWaySafety:
    state Empty:
        on red_enter -> RedBusy
        on blue_enter -> BlueBusy
    state RedBusy:
        on red_exit -> Empty
    state BlueBusy:
        on blue_exit -> Empty

## Guarded bridge controller coordinating access.
monitor BridgeController:
    state Free:
        on red_enter -> RedCrossing
        on blue_enter -> BlueCrossing
    state RedCrossing:
        on red_exit -> Free
    state BlueCrossing:
        on blue_exit -> Free

progress RedProgress = {red_enter}

system SingleLaneBridge:
    compose:
        red: RedCar
        blue: BlueCar
        ctrl: BridgeController
    check:
        deadlock_free
        satisfies OneWaySafety
        satisfies RedProgress
        ltl: always (red_enter -> eventually red_exit)

def main() -> int:
    print("SingleLaneBridge passed deadlock_free, OneWaySafety, RedProgress, and LTL!")
    return 0
`,
      stdin: ''
    },
    workflow: {
      code: `##! Order settlement workflow verified by SPARK + FSP/LTS + Petri / WF-Net.
##! Try deleting \`release verifier_slot\` to watch the Petri kernel catch the resource leak!

type Money = int[0..1_000_000]
type TxAmount = int[1..10_000]

entity Account:
    balance: Money
    escrow: Money
    invariant: balance + escrow <= 1_000_000

port AuditLog:
    protocol:
        state Closed:
            on open_log -> Open
        state Open:
            on write_entry -> Open
            on close_log -> Closed
    extern def open_log()
    extern def write_entry(amt: TxAmount, ok: bool)
    extern def close_log()

def lock_funds(mut acc: Account, amt: TxAmount) -> bool:
    requires: acc.balance + acc.escrow <= 990_000
    ensures: acc.balance + acc.escrow == old(acc.balance) + old(acc.escrow)
    if acc.balance >= amt:
        acc.balance = acc.balance - amt
        acc.escrow = acc.escrow + amt
        return True
    return False

monitor VaultMutex:
    writers: control int[0..1] = 0
    state Unlocked:
        invariant: writers == 0
        on acquire -> Locked:
            writers = 1
    state Locked:
        invariant: writers == 1
        on release -> Unlocked:
            writers = 0

## Lock funds, then settle vault and audit log in parallel without leaks.
workflow HandleOrder(mut acc: Account, amt: TxAmount) -> bool:
    verify: sound, 1_safe
    pool verifier_slot: int[0..2] = 2

    start -> check_and_lock:
        ok = False
        if acc.balance + acc.escrow <= 990_000:
            ok = lock_funds(mut acc, amt)

    choice after check_and_lock:
        when ok -> parallel_settle
        when not ok -> reject_tx

    fork parallel_settle:
        branch commit_vault:
            sync VaultMutex.acquire
            sync VaultMutex.release
        branch risk_audit:
            acquire verifier_slot
            call AuditLog.open_log()
            call AuditLog.write_entry(amt, True)
            call AuditLog.close_log()
            release verifier_slot
    join settle_done

    step finalize_ok after settle_done -> done:
        return True
    step reject_tx -> done:
        return False

def main() -> int:
    acc = Account(balance=1000, escrow=0)
    ok1 = run_workflow HandleOrder(mut acc, 250)
    ok2 = run_workflow HandleOrder(mut acc, 5000)
    print(f"HandleOrder ok1={ok1} ok2={ok2} balance={acc.balance} escrow={acc.escrow}")
    return 0
`,
      stdin: ''
    },
    alloy: {
      code: `##! Bounded relational filesystem model verified by the Alloy / Kodkod kernel.
##! Compiled to CNF and solved by Anima's built-in CDCL SAT solver.

## File node.
entity File:
    name: str

## Directory node with child \`subdirs\` and \`files\` relations.
entity Dir:
    name: str
    rel subdirs -> 0..* Dir
    rel files -> 0..* File

## Prove acyclicity, unique root, and disjoint subdirectories up to scope 4.
model FileSystem:
    scope Dir = 4
    scope File = 4
    fact AcyclicDirs: acyclic(Dir.subdirs)
    fact SingleParent: forall d: Dir => lone(d.~subdirs)
    fact UniqueRoot: one r: Dir => forall d: Dir => d in r.*subdirs

    assert NoSelfDir: forall d: Dir => d not in d.^subdirs
    assert Disjoint: forall a, b: Dir => (a != b => no(a.subdirs & b.subdirs))

def main() -> int:
    print("FileSystem relational assertions proved by CDCL SAT!")
    return 0
`,
      stdin: ''
    },
    protocol: {
      code: `##! Two-phase commit protocol verified by Distributed Protocol BMC.
##! Explores async, drop, duplicate, reorder, and crash faults up to bound 8.

## Verify atomic commit/abort agreement across \`Coordinator\` and \`Participant\`.
protocol TwoPhaseCommit:
    role Coordinator(1):
        state phase: int[0..2] = 0
        state yes_mask: int[0..3] = 0
        state prepared_sent: bool = False
    role Participant(2):
        state phase: int[0..3] = 0

    message Prepare(r: int[0..0])
    message VoteYes(from_id: int[0..1])
    message VoteNo(from_id: int[0..1])
    message Commit(r: int[0..0])
    message Abort(r: int[0..0])

    network: async, drop, duplicate, reorder, crash
    max_inflight: 4
    bound: 8

    action Coordinator.send_prepare(self):
        when not self.prepared_sent and self.phase == 0
        self.prepared_sent = True
        broadcast Participant: Prepare(r=0)

    action Participant.vote_yes(self) on recv Prepare(r):
        when self.phase == 0
        self.phase = 1
        send Coordinator[0]: VoteYes(from_id=self.id)

    action Participant.vote_no(self) on recv Prepare(r):
        when self.phase == 0
        self.phase = 3
        send Coordinator[0]: VoteNo(from_id=self.id)

    action Coordinator.on_yes(self) on recv VoteYes(from_id):
        when self.phase == 0
        self.yes_mask = self.yes_mask | (1 << from_id)
        if self.yes_mask == 3:
            self.phase = 1
            broadcast Participant: Commit(r=0)

    action Coordinator.on_no(self) on recv VoteNo(from_id):
        when self.phase == 0
        self.phase = 2
        broadcast Participant: Abort(r=0)

    action Participant.on_commit(self) on recv Commit(r):
        self.phase = 2

    action Participant.on_abort(self) on recv Abort(r):
        self.phase = 3

    invariant Atomicity:
        forall p1 in Participant, p2 in Participant:
            not (p1.phase == 2 and p2.phase == 3)

    reachable CanCommit:
        exists p in Participant: p.phase == 2

    reachable CanAbort:
        exists p in Participant: p.phase == 3

def main() -> int:
    print("TwoPhaseCommit atomicity proved under async/drop/duplicate/reorder/crash faults!")
    return 0
`,
      stdin: ''
    },
    settlement: {
      code: `##! Order settlement · 五核联合：订单结算
##! Run the local workflow. Ownership and delivery are bounded models,
##! not a proof of a real network. 归属和投递只在模型范围内检查。

type Money = int[0..10000]
type Amount = int[1..1000]

entity Account:
    balance: Money
    escrow: Money
    invariant: balance + escrow <= 10000

entity Order:
    amount: Amount
    rel buyer -> 1 Account

## 1. SPARK · 资金守恒。Try replacing + amt with + 1.
def hold(mut acc: Account, amt: Amount) -> bool:
    ensures: acc.balance + acc.escrow == old(acc.balance) + old(acc.escrow)
    if acc.balance >= amt:
        acc.balance = acc.balance - amt
        acc.escrow = acc.escrow + amt
        return True
    return False

## 2. FSP/LTS · 先预留再记账。Try swapping the two sync lines.
monitor Ledger:
    state Ready:
        on reserve -> Held
    state Held:
        on post -> Ready

## 3. Petri · 并行记账和审计。Try deleting release audit_slot.
workflow Settle(mut acc: Account, amt: Amount) -> bool:
    verify: sound, 1_safe
    pool audit_slot: int[0..1] = 1

    start -> check_funds:
        ok = hold(mut acc, amt)

    choice after check_funds:
        when ok -> settle_order
        when not ok -> reject_order

    fork settle_order:
        branch booking:
            sync Ledger.reserve
            sync Ledger.post
        branch audit:
            acquire audit_slot
            step record_order
            release audit_slot
    join recorded

    step accept_order after recorded -> done:
        return True
    step reject_order -> done:
        return False

system Checkout:
    compose:
        order: Settle
        ledger: Ledger
    check:
        deadlock_free
        ltl: always (order.reserve -> eventually order.post)

## 4. Alloy · 不同买家不能共享订单。Try changing != to == in NoSharedOrder.
model Ownership:
    scope Order = 3
    scope Account = 2
    assert NoSharedOrder: forall a, b: Account => (a != b => no(a.~buyer & b.~buyer))
    run HasOrder: exists o: Order => some(o.buyer)

## 5. BMC · 单笔订单重复投递不重复入账。Try changing == 0 to < 2.
protocol Posting:
    role CheckoutService(1):
        state sent: bool = False
    role Bookkeeper(1):
        state credits: int[0..2] = 0
    message Credit()
    network: async, duplicate
    max_inflight: 2
    bound: 4

    action CheckoutService.submit(self):
        when not self.sent
        self.sent = True
        send Bookkeeper[0]: Credit()

    action Bookkeeper.receive_credit(self) on recv Credit():
        when self.credits == 0
        self.credits = self.credits + 1

    invariant AtMostOnce:
        forall b in Bookkeeper: b.credits <= 1
    reachable CanPost:
        exists b in Bookkeeper: b.credits == 1

## A successful order and an overdraft · 第一笔成功，第二笔余额不足。
def main() -> int:
    acc = Account(balance=1000, escrow=0)
    first = Order(amount=250, buyer=acc)
    second = Order(amount=900, buyer=acc)
    ok1 = run_workflow Settle(mut acc, first.amount)
    ok2 = run_workflow Settle(mut acc, second.amount)
    print(f"250: {ok1}, 900: {ok2}")
    print(f"balance={acc.balance} escrow={acc.escrow} total={acc.balance + acc.escrow}")
    return 0
`,
      stdin: ''
    },
    stdin_cli: {
      code: `##! Interactive stdin + multiline f-string + \`##\` documentation showcase.
##! Open the Stdin panel below to edit input lines, or click Doc / Format / Lint!

import std.io as io

## Format a greeting banner using a dedented multiline f-string.
def make_banner(name: str, count: int[0..1000]) -> str:
    return f"""
    ================================
    Hello, {name}!
    Lines processed: {count}
    ================================
    """

## Read lines from stdin and echo them with verified bounds.
def main() -> int:
    name = "Anima"
    count: int[0..1000] = 0
    match io.read_line():
        Ok(line) ->
            name = line
            count = count + 1
        Err(_) ->
            print("(stdin was empty, using default name)")
    print(make_banner(name, count))
    return 0
`,
      stdin: 'Nemo\n'
    }
  };

  // DOM elements
  const editor = document.getElementById('pg-editor');
  const highlightPre = document.getElementById('pg-highlight');
  const highlightCode = document.getElementById('pg-highlight-code');
  const gutter = document.getElementById('pg-gutter');
  const presetSelect = document.getElementById('pg-preset');
  const stdinInput = document.getElementById('pg-stdin');
  const explainToggle = document.getElementById('pg-explain');

  const btnRun = document.getElementById('pg-btn-run');
  const btnCheck = document.getElementById('pg-btn-check');
  const btnFormat = document.getElementById('pg-btn-format');
  const btnLint = document.getElementById('pg-btn-lint');
  const btnDoc = document.getElementById('pg-btn-doc');
  const btnShare = document.getElementById('pg-btn-share');
  const btnStop = document.getElementById('pg-btn-stop');

  const statusBar = document.getElementById('pg-status');
  const statusDot = document.getElementById('pg-status-dot');
  const statusText = document.getElementById('pg-status-text');
  const statusTime = document.getElementById('pg-status-time');
  const kernelsRow = document.getElementById('pg-kernels');

  const outStdout = document.getElementById('pg-out-stdout');
  const outStderr = document.getElementById('pg-out-stderr');
  const outVerify = document.getElementById('pg-out-verify');
  const outDiags = document.getElementById('pg-out-diags');
  const outDoc = document.getElementById('pg-out-doc');

  const tabBtns = Array.from(document.querySelectorAll('[data-pg-tab]'));
  const tabPanels = Array.from(document.querySelectorAll('[data-pg-panel]'));

  if (!editor) return;

  // Populate presets
  T.presets.forEach((p) => {
    const opt = document.createElement('option');
    opt.value = p.id;
    opt.textContent = p.label;
    presetSelect.appendChild(opt);
  });

  function switchTab(name) {
    tabBtns.forEach((b) => b.classList.toggle('active', b.getAttribute('data-pg-tab') === name));
    tabPanels.forEach((p) => p.classList.toggle('active', p.getAttribute('data-pg-panel') === name));
  }
  tabBtns.forEach((b) => {
    b.addEventListener('click', () => switchTab(b.getAttribute('data-pg-tab')));
  });

  // Syntax highlight + line numbers sync
  function renderEditor() {
    const src = editor.value;
    if (checkedSource !== null && src !== checkedSource) {
      checkedSource = null;
      renderKernels([]);
      outDiags.textContent = outVerify.textContent = outStdout.textContent = outStderr.textContent = '';
      outStderr.hidden = true;
      if (!busy) setStatus('ready', isZh ? '源码已修改，请重新验证' : 'Source changed. Check again.');
    }
    const hl = typeof window.AnimaHighlight === 'function'
      ? window.AnimaHighlight(src)
      : src.replace(/&/g, '&amp;').replace(/</g, '&lt;').replace(/>/g, '&gt;');
    // Trailing newline keeps scroll height matched when source ends with \n
    highlightCode.innerHTML = hl + (src.endsWith('\n') ? '\n' : '');
    const lineCount = src.split('\n').length;
    let nums = '';
    for (let i = 1; i <= lineCount; i++) {
      nums += i + '\n';
    }
    gutter.textContent = nums;
    syncScroll();
  }

  function syncScroll() {
    highlightPre.scrollTop = editor.scrollTop;
    highlightPre.scrollLeft = editor.scrollLeft;
    gutter.scrollTop = editor.scrollTop;
  }

  editor.addEventListener('input', renderEditor);
  editor.addEventListener('scroll', syncScroll);

  // Comfortable editing: Tab inserts 4 spaces (Shift+Tab or Escape then Tab moves focus),
  // Enter preserves indent & continues ## / ##!, Ctrl+Enter runs
  let escapeNextTab = false;
  editor.addEventListener('blur', () => { escapeNextTab = false; });
  editor.addEventListener('keydown', (e) => {
    if (e.key === 'Escape') {
      escapeNextTab = true;
      return;
    }
    if ((e.ctrlKey || e.metaKey) && e.key === 'Enter') {
      escapeNextTab = false;
      e.preventDefault();
      runAction('run');
      return;
    }
    if (e.key === 'Tab') {
      if (e.shiftKey || e.ctrlKey || e.altKey || e.metaKey || escapeNextTab) {
        escapeNextTab = false;
        return;
      }
      e.preventDefault();
      const start = editor.selectionStart;
      const end = editor.selectionEnd;
      const val = editor.value;
      editor.value = val.slice(0, start) + '    ' + val.slice(end);
      editor.selectionStart = editor.selectionEnd = start + 4;
      renderEditor();
      return;
    }
    escapeNextTab = false;
    if (e.key === 'Enter') {
      const start = editor.selectionStart;
      const val = editor.value;
      const lineStart = val.lastIndexOf('\n', start - 1) + 1;
      const curLine = val.slice(lineStart, start);
      const indentMatch = curLine.match(/^([ \t]*)/);
      let indent = indentMatch ? indentMatch[1] : '';
      const trimmed = curLine.trim();
      let prefix = indent;
      if (trimmed.startsWith('##! ')) {
        prefix = indent + '##! ';
      } else if (trimmed.startsWith('## ') && !trimmed.startsWith('###')) {
        prefix = indent + '## ';
      } else if (trimmed.endsWith(':')) {
        prefix = indent + '    ';
      }
      if (prefix.length > 0) {
        e.preventDefault();
        const end = editor.selectionEnd;
        editor.value = val.slice(0, start) + '\n' + prefix + val.slice(end);
        editor.selectionStart = editor.selectionEnd = start + 1 + prefix.length;
        renderEditor();
      }
    }
  });

  // Base64URL helpers for #code= sharing
  function encodeCode(str) {
    if (typeof window.AnimaEncodeCode === 'function') return window.AnimaEncodeCode(str);
    const bytes = new TextEncoder().encode(str);
    let bin = '';
    bytes.forEach((b) => { bin += String.fromCharCode(b); });
    return btoa(bin).replace(/\+/g, '-').replace(/\//g, '_').replace(/=+$/, '');
  }

  function decodeCode(b64) {
    if (typeof window.AnimaDecodeCode === 'function') return window.AnimaDecodeCode(b64);
    const padded = b64.replace(/-/g, '+').replace(/_/g, '/') + '==='.slice((b64.length + 3) % 4);
    const bin = atob(padded);
    const bytes = new Uint8Array(bin.length);
    for (let i = 0; i < bin.length; i++) bytes[i] = bin.charCodeAt(i);
    return new TextDecoder().decode(bytes);
  }

  const DRAFT_KEY = 'anima-pg-lang-draft';
  const exampleId = new URLSearchParams(location.hash.slice(1)).get('example');
  const exampleNote = document.createElement('p');
  exampleNote.textContent = isZh
    ? '此示例默认只验证。实际网络或文件操作需要在本地运行。'
    : 'Check only by default. Run locally for real network or file access.';
  exampleNote.hidden = true;
  exampleNote.setAttribute('role', 'status');
  document.querySelector('.pg-toolbar').after(exampleNote);

  async function loadExample() {
    const url = isZh ? '../examples.json' : './examples.json';
    const response = await fetch(url);
    if (!response.ok) throw new Error(`HTTP ${response.status}`);
    const examples = await response.json();
    if (!Object.prototype.hasOwnProperty.call(examples, exampleId) || typeof examples[exampleId].code !== 'string') {
      throw new Error(isZh ? '未找到示例' : 'Unknown example');
    }
    const item = examples[exampleId];
    const id = 'example:' + exampleId;
    PRESET_SOURCES[id] = item;
    presetSelect.add(new Option(item.title || exampleId, id));
    presetSelect.value = id;
    editor.value = item.code;
    stdinInput.value = item.stdin || '';
    if (item.stdin) stdinInput.closest('details').open = true;
    exampleNote.hidden = !item.checkOnly;
    renderEditor();
  }

  // Preserve unsaved editor, stdin, and selected preset when switching between EN and zh-CN
  document.querySelectorAll('[data-lang-switch]').forEach((link) => {
    link.addEventListener('click', () => {
      if (editor.readOnly) return;
      try {
        sessionStorage.setItem(DRAFT_KEY, JSON.stringify({
          hash: location.hash,
          checkOnly: !exampleNote.hidden,
          code: editor.value,
          stdin: stdinInput ? stdinInput.value : '',
          preset: presetSelect ? presetSelect.value : ''
        }));
      } catch {
        // Ignore storage errors when browser storage is blocked.
      }
    }, true);
  });

  function loadInitialCode() {
    try {
      const savedDraft = sessionStorage.getItem(DRAFT_KEY);
      if (savedDraft) {
        sessionStorage.removeItem(DRAFT_KEY);
        const parsed = JSON.parse(savedDraft);
        if (parsed && parsed.hash === location.hash && typeof parsed.code === 'string') {
          if (presetSelect && typeof parsed.preset === 'string' && PRESET_SOURCES[parsed.preset]) {
            presetSelect.value = parsed.preset;
          } else {
            presetSelect.selectedIndex = -1;
          }
          exampleNote.hidden = !parsed.checkOnly;
          editor.value = parsed.code;
          if (stdinInput && typeof parsed.stdin === 'string') {
            stdinInput.value = parsed.stdin;
          }
          renderEditor();
          return false;
        }
      }
    } catch {
      // Ignore storage/parse errors and fall through to URL hash / preset.
    }
    const hash = window.location.hash || '';
    if (exampleId !== null) return true;
    const match = hash.match(/(?:^#|&)code=([^&]+)/);
    if (match) {
      try {
        editor.value = decodeCode(match[1]);
        presetSelect.selectedIndex = -1;
        exampleNote.hidden = new URLSearchParams(hash.slice(1)).get('check') !== '1';
        const stdinMatch = hash.match(/(?:^#|&)stdin=([^&]+)/);
        if (stdinMatch && stdinInput) {
          stdinInput.value = decodeCode(stdinMatch[1]);
        }
        renderEditor();
        return true;
      } catch {
        // Fall through to default preset
      }
    }
    const presetMatch = hash.match(/(?:^#|&)preset=([a-z0-9_]+)/i);
    const initialId = (presetMatch && PRESET_SOURCES[presetMatch[1]]) ? presetMatch[1] : 'escrow';
    presetSelect.value = initialId;
    editor.value = PRESET_SOURCES[initialId].code;
    if (stdinInput) stdinInput.value = PRESET_SOURCES[initialId].stdin;
    renderEditor();
    return true;
  }

  presetSelect.addEventListener('change', () => {
    const p = PRESET_SOURCES[presetSelect.value];
    if (!p) return;
    exampleNote.hidden = !p.checkOnly;
    editor.value = p.code;
    if (stdinInput) stdinInput.value = p.stdin || '';
    renderEditor();
    if (workerReady && !busy) {
      runAction(p.checkOnly ? 'check' : 'run');
    }
  });

  // Status UI helpers
  function setStatus(kind, msg, durationMs) {
    statusBar.dataset.state = kind; // loading | ready | running | pass | fail
    statusDot.className = 'pg-dot pg-dot-' + kind;
    statusText.textContent = msg;
    statusTime.textContent = typeof durationMs === 'number' ? `${durationMs} ms` : '';
  }

  function setBusy(isBusy) {
    busy = isBusy;
    const disableActions = isBusy || !workerReady;
    [btnRun, btnCheck, btnFormat, btnLint, btnDoc].forEach((b) => {
      if (b) b.disabled = disableActions;
    });
    if (btnStop) btnStop.disabled = !isBusy;
  }

  function renderKernels(kernels) {
    kernelsRow.innerHTML = '';
    if (!kernels || kernels.length === 0) return;
    kernels.forEach((k) => {
      const pill = document.createElement('span');
      const labels = isZh
        ? { proved: '已证明', bounded_pass: '有界检查通过', not_applicable: '不适用', failed: '失败', unknown: '未知' }
        : { proved: 'Proved', bounded_pass: 'Bounded check passed', not_applicable: 'N/A', failed: 'Failed', unknown: 'Unknown' };
      const style = ['proved', 'bounded_pass'].includes(k.status) ? 'pass' : k.status === 'not_applicable' ? 'pg-muted' : 'fail';
      pill.className = 'pg-kernel-pill ' + style;
      pill.title = k.summary;
      pill.textContent = `${k.name}: ${labels[k.status] || labels.unknown}`;
      kernelsRow.appendChild(pill);
    });
  }

  function append(parent, tag, text = '') {
    const node = document.createElement(tag);
    node.textContent = text;
    parent.appendChild(node);
    return node;
  }

  function showWitness(parent, c) {
    if (!c) return;
    if (c.kind === 'trace') {
      if (!c.trace?.length) {
        append(parent, 'div', isZh ? '失败前未记录状态迁移' : 'No transitions recorded before the failure');
        return;
      }
      const list = append(parent, 'ol');
      for (const step of c.trace || []) {
        const item = append(list, 'li');
        if (step.index === c.cycle_start) append(item, 'strong', isZh ? '循环起点 · ' : 'Cycle starts · ');
        const actor = [step.actor, step.target].filter(Boolean).join(' → ');
        const states = step.from_id == null ? '' : `#${step.from_id} → #${step.to_id}`;
        append(item, 'span', [actor, step.kind, step.action, states].filter(Boolean).join(' · '));
        if (step.detail) append(item, 'div', step.detail);
      }
      return;
    }
    if (c.instance && !c.graph) return append(parent, 'div', c.instance);
    const table = append(parent, 'table');
    function row(name, value) {
      const tr = append(table, 'tr');
      append(tr, 'th', name).scope = 'row';
      append(tr, 'td', value);
    }
    for (const [k, v] of Object.entries(c.assignment_exact || c.assignment || {})) row(k, v);
    if (c.graph) {
      for (const [name, atoms] of Object.entries(c.graph.entities)) row(name, atoms.join(', ') || '∅');
      for (const [name, edges] of Object.entries(c.graph.relations)) {
        row(name, edges.map(e => `${e.from} → ${e.to}`).join('\n') || '∅');
      }
    }
  }

  function renderDiagnostics(diags, stderr) {
    outDiags.textContent = diags?.length ? '' : (stderr || T.noDiags);
    if (!diags?.length) return;
    const source = editor.value;
    const lines = source.split('\n');
    const offsets = [0];
    for (const line of lines) offsets.push(offsets.at(-1) + line.length + 1);
    for (const d of diags) {
      const issue = append(outDiags, 'section');
      issue.className = 'pg-issue';
      const loc = d.location;
      if (loc?.line > 0 && loc.line <= lines.length) {
        const jump = append(issue, 'button', `${loc.file}:${loc.line}:${loc.col}`);
        jump.onclick = () => {
          if (source !== editor.value) return;
          const i = loc.line - 1;
          // Anima columns count UTF-8 bytes, textarea selections count UTF-16 units.
          const bytes = new TextEncoder().encode(lines[i]);
          const col = new TextDecoder().decode(bytes.subarray(0, Math.max(0, loc.col - 1))).length;
          editor.focus();
          editor.setSelectionRange(offsets[i] + col, offsets[i] + lines[i].length);
          editor.scrollTop = i * parseFloat(getComputedStyle(editor).lineHeight) - editor.clientHeight / 3;
          syncScroll();
        };
      }
      append(issue, 'div', `[${d.kernel}/${d.code}] ${d.message}`);
      if (d.scope) append(issue, 'div', d.scope);
      showWitness(issue, d.counterexample);
      if (d.formula) {
        const details = append(issue, 'details');
        append(details, 'summary', isZh ? '验证条件' : 'Verification condition');
        append(details, 'div', d.formula);
      }
      if (d.suggestion) {
        const { line, insert } = d.suggestion;
        const label = isZh ? '限制调用条件并重新验证' : 'Restrict callers and recheck';
        append(issue, 'button', `${label}: ${insert.trim()}`).onclick = () => {
          if (source !== editor.value || busy || !workerReady) return;
          editor.setRangeText(insert, offsets[line - 1], offsets[line - 1], 'select');
          renderEditor();
          runAction('check');
        };
      }
    }
  }

  // Worker management
  const workerUrl = isZh ? '../playground-worker.js' : './playground-worker.js';
  let worker = null;
  let workerReady = false;
  let busy = false;
  let reqCounter = 0;
  let pendingAction = null;
  let pendingSource = null;
  let checkedSource = null;

  function spawnWorker(autoRunOnReady) {
    if (worker) {
      try { worker.terminate(); } catch { /* ignore */ }
    }
    workerReady = false;
    setBusy(false);
    setStatus('loading', T.loading);

    worker = new Worker(workerUrl);
    worker.onmessage = (event) => {
      const msg = event.data;
      if (!msg) return;
      if (msg.type === 'ready' && msg.schema !== 'anima.diagnostics/v2') {
        worker.terminate();
        setStatus('fail', isZh
          ? '页面与验证器版本不匹配，请强制刷新页面。'
          : 'Page and verifier versions do not match. Hard-refresh this page.');
        return;
      }
      if (msg.type === 'ready') {
        workerReady = true;
        setBusy(false);
        setStatus('ready', T.ready);
        if (autoRunOnReady) {
          runAction(exampleNote.hidden ? 'run' : 'check');
        }
        return;
      }
      if (msg.type === 'init-error') {
        workerReady = false;
        setBusy(false);
        setStatus('fail', `${T.initErr}: ${msg.error}`);
        outStderr.textContent = msg.error;
        outStderr.hidden = false;
        return;
      }
      if (msg.type === 'result' && msg.id === reqCounter) {
        handleResult(msg.resp);
      }
    };
    worker.onerror = (err) => {
      workerReady = false;
      setBusy(false);
      setStatus('fail', `${T.initErr}: ${err.message || 'Worker error'}`);
    };
  }

  function runAction(action) {
    if (!workerReady || busy) return;
    reqCounter++;
    pendingAction = action;
    pendingSource = editor.value;
    setBusy(true);
    const labelMap = {
      run: T.running,
      check: T.checking,
      format: T.formatting,
      lint: T.linting,
      doc: T.docgen
    };
    setStatus('running', labelMap[action] || T.running);
    worker.postMessage({
      type: 'exec',
      id: reqCounter,
      req: {
        action,
        source: editor.value,
        stdin: stdinInput ? stdinInput.value : '',
        explain: !!(explainToggle && explainToggle.checked)
      }
    });
  }

  function handleResult(resp) {
    setBusy(false);
    if (pendingSource !== editor.value) {
      setStatus('ready', isZh ? '源码已修改，请重新验证' : 'Source changed. Check again.');
      return;
    }
    checkedSource = pendingSource;
    const action = resp.action || pendingAction || 'run';
    renderKernels(resp.kernels);

    if (action === 'format') {
      if (resp.ok && typeof resp.formatted === 'string') {
        editor.value = resp.formatted;
        renderEditor();
        setStatus('pass', T.formattedOk, resp.duration_ms);
      } else {
        setStatus('fail', `${T.errStage} (${resp.stage || 'format'})`, resp.duration_ms);
        outStderr.textContent = resp.stderr || '';
        outStderr.hidden = !resp.stderr;
        switchTab('output');
      }
      return;
    }

    if (action === 'lint') {
      outVerify.textContent = resp.verify_text || resp.stderr || '';
      renderDiagnostics(resp.diagnostics, resp.stderr);
      if (resp.ok) {
        const count = (resp.diagnostics && resp.diagnostics.length) || 0;
        setStatus(count === 0 ? 'pass' : 'fail', `${T.lintOk} (${count})`, resp.duration_ms);
        switchTab('diags');
      } else {
        setStatus('fail', `${T.errStage} (${resp.stage || 'lint'})`, resp.duration_ms);
        switchTab('diags');
      }
      return;
    }

    if (action === 'doc') {
      if (resp.ok) {
        outDoc.textContent = resp.doc_markdown || T.noDoc;
        setStatus('pass', T.docOk, resp.duration_ms);
        switchTab('doc');
      } else {
        setStatus('fail', `${T.errStage} (${resp.stage || 'doc'})`, resp.duration_ms);
        outStderr.textContent = resp.stderr || '';
        outStderr.hidden = !resp.stderr;
        switchTab('output');
      }
      return;
    }

    // run or check
    outVerify.textContent = resp.verify_text || '';
    renderDiagnostics(resp.diagnostics, resp.stderr);

    if (resp.stdout) {
      outStdout.textContent = resp.stdout;
      outStdout.classList.remove('pg-muted');
    } else if (resp.ok && action === 'run') {
      outStdout.textContent = T.noOutput;
      outStdout.classList.add('pg-muted');
    } else {
      outStdout.textContent = '';
    }

    if (resp.stderr) {
      outStderr.textContent = resp.stderr;
      outStderr.hidden = false;
    } else {
      outStderr.textContent = '';
      outStderr.hidden = true;
    }

    if (resp.ok) {
      setStatus('pass', action === 'run' ? T.verifiedAndRan : T.verifiedOnly, resp.duration_ms);
      switchTab(action === 'check' ? 'verify' : 'output');
    } else {
      const msg = resp.stage === 'verify' ? T.verifyRejected : `${T.errStage} (${resp.stage || 'error'})`;
      setStatus('fail', msg, resp.duration_ms);
      switchTab(resp.diagnostics?.length ? 'diags' : 'output');
    }
  }

  // Wire toolbar buttons
  btnRun.addEventListener('click', () => runAction('run'));
  btnCheck.addEventListener('click', () => runAction('check'));
  btnFormat.addEventListener('click', () => runAction('format'));
  btnLint.addEventListener('click', () => runAction('lint'));
  btnDoc.addEventListener('click', () => runAction('doc'));
  btnStop.addEventListener('click', () => {
    reqCounter++;
    spawnWorker(false);
    setStatus('ready', T.stopped);
  });
  btnShare.addEventListener('click', async () => {
    let hash = '#code=' + encodeCode(editor.value);
    if (!exampleNote.hidden) hash += '&check=1';
    if (stdinInput && stdinInput.value) {
      hash += '&stdin=' + encodeCode(stdinInput.value);
    }
    const url = window.location.origin + window.location.pathname + hash;
    try {
      window.history.replaceState(null, '', hash);
      await navigator.clipboard.writeText(url);
      const orig = btnShare.textContent;
      btnShare.textContent = T.copiedLink;
      setTimeout(() => { btnShare.textContent = orig; }, 1600);
    } catch {
      window.location.hash = hash;
    }
  });

  // Boot!
  async function boot() {
    outDoc.textContent = T.noDoc;
    outDiags.textContent = T.noDiags;
    if (exampleId !== null) {
      editor.readOnly = stdinInput.readOnly = presetSelect.disabled = btnShare.disabled = true;
      try {
        await loadExample();
      } catch (err) {
        exampleNote.hidden = false;
        exampleNote.textContent = (isZh ? '示例加载失败：' : 'Could not load example: ') + err.message;
        presetSelect.selectedIndex = -1;
        spawnWorker(false);
        return;
      } finally {
        editor.readOnly = stdinInput.readOnly = presetSelect.disabled = btnShare.disabled = false;
      }
    }
    spawnWorker(loadInitialCode());
  }
  boot();
})();
