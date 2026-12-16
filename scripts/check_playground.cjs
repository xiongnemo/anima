// Exercise the staged worker and its actual WASM binary without a browser.
const assert = require('node:assert/strict');
const { createHash } = require('node:crypto');
const { readFileSync } = require('node:fs');
const { resolve } = require('node:path');

const root = process.argv[2];
function asset(url) {
  const [file, version] = url.split('?v=');
  const path = resolve(root, file);
  const hash = createHash('sha256').update(readFileSync(path)).digest('hex');
  assert.equal(version, hash.slice(0, 16), url);
  return path;
}

const html = readFileSync(resolve(root, 'playground.html'), 'utf8');
const controller = readFileSync(asset(html.match(/src="(\.\/playground\.js[^"]*)"/)[1]), 'utf8');
const worker = asset(controller.match(/'(\.\/playground-worker\.js[^']*)'/)[1]);
const source = controller.match(/settlement:\s*\{\s*code: `([^`]+)`/)[1];

globalThis.importScripts = url => require(asset(url));
globalThis.fetch = async url => new Response(readFileSync(asset(url)), {
  headers: { 'Content-Type': 'application/wasm' }
});
const ready = new Promise(done => {
  globalThis.self = globalThis;
  self.postMessage = done;
  require(worker);
});

async function run(code, stdin = '', action = 'run') {
  return new Promise(done => {
    self.postMessage = msg => done(msg.resp);
    self.onmessage({ data: { type: 'exec', req: { action, source: code, stdin } } });
  });
}

function checkReference(catalog, lang) {
  const read = file => readFileSync(resolve(root, lang, file), 'utf8');
  const index = read('stdlib.html');
  const overview = read('reference.html');
  const modules = [...index.matchAll(/class="api-row" id="(\w+)"/g)].map(m => m[1]);
  assert.ok(modules.length >= 27);
  for (const anchor of ['overview', 'cli-time', 'collections', 'data', 'nul-rules']) {
    assert.ok(index.includes(`id="${anchor}"`), anchor);
  }
  const members = new Map();
  const search = new Map([...index.matchAll(/href="\.\/(stdlib-\w+\.html#[\w.]+)" data-terms="([^"]+)"/g)]
    .map(([, key, terms]) => [key, terms]));
  const sidebar = page => [...page.matchAll(/href="\.\/(stdlib-\w+\.html#[\w.]+)" data-terms=/g)].map(m => m[1]);
  const links = sidebar(index);
  for (const module of modules) {
    const file = `stdlib-${module}.html`;
    const page = read(file);
    assert.ok(overview.includes(`href="./${file}"`), file);
    assert.ok(page.includes(`href="${lang ? '../' : './zh/'}${file}" data-lang-switch`), file);
    assert.deepEqual(sidebar(page), links, file);
    assert.ok(page.includes(`href="./${file}" title=`));
    const ids = [...page.matchAll(/\bid="([^"]+)"/g)].map(m => m[1]);
    assert.equal(new Set(ids).size, ids.length, file);
    const entries = [...page.matchAll(/<article class="api-entry" id="([^"]+)">([^]*?)<\/article>/g)];
    assert.ok(entries.length, file);
    for (const [, id, body] of entries) {
      const key = `${file}#${id}`;
      const displayed = body.match(/<code class="api-signature">([^<]+)<\/code>/)[1];
      assert.ok(search.get(key)?.startsWith(displayed), `missing searchable signature: ${key}`);
      const sig = displayed.replaceAll('&gt;', '>');
      assert.match(body, /<p>[^<]+<\/p>/, key);
      if (/<small>(Function|Procedure|Method|Constructor|函数|过程|方法|构造器)<\/small>/.test(body)) {
        for (const line of sig.split('\n')) assert.match(line, /\(.*\) -> .+$/, key);
      }
      members.set(key, sig);
    }
    const examples = [...page.matchAll(/(?:#example=|data-pg-example=")([\w-]+)/g)];
    assert.ok(examples.length, file);
    for (const [, id] of examples) assert.ok(catalog[id], id);
  }
  assert.deepEqual(links.sort(), [...members.keys()].sort());
  assert.equal(members.get('stdlib-cli.html#target_os'), 'cli.target_os() -> str');
  assert.equal(members.get('stdlib-fs.html#File.read_bytes'),
    'File.read_bytes(max_bytes: int[1..1048576]) -> Result[bytes.ByteView, FileError]');
  assert.equal(members.get('stdlib-set.html#add_int'), 'sets.add_int(mut s: IntSet, x: int) -> bool');
  assert.ok(!members.has('stdlib-fp.html#zip'));
  return members;
}

async function check() {
  const msg = await ready;
  assert.equal(msg.type, 'ready', msg.error);
  assert.equal(msg.schema, 'anima.diagnostics/v2');
  const catalog = JSON.parse(readFileSync(asset(controller.match(/'(\.\/examples\.json[^']*)'/)[1]), 'utf8'));
  assert.deepEqual(checkReference(catalog, ''), checkReference(catalog, 'zh/'));
  assert.equal(catalog.orders_check.checkOnly, true);
  for (const lang of ['', 'zh/']) {
    const index = readFileSync(resolve(root, lang + 'examples.html'), 'utf8');
    for (const [id, item] of Object.entries(catalog)) {
      if (item.title) {
        assert.ok(index.includes(`href="./playground.html#example=${id}"`), lang + id);
        assert.equal(item.code, readFileSync(resolve(__dirname, '../examples', item.title), 'utf8'));
      }
    }
  }
  for (const [id, item] of Object.entries(catalog)) {
    const result = await run(item.code, item.stdin, item.checkOnly ? 'check' : 'run');
    if (id === 'doc-unassigned') {
      assert.equal(result.ok, false);
      assert.match(result.stderr, /not assigned on every path/);
    } else {
      assert.equal(result.ok, true, `${id}: ${result.stderr}`);
    }
  }
  for (const lang of ['', 'zh/']) {
    for (const [module, output] of Object.entries({
      argparse: 'data.txt 3 True',
      strings: 'A//中 Ok(2)\nErr(invalid UTF-8)',
      set: 'Some(A) [-2, 1, 10]',
      context: 'True',
      decimal: '12.84\nOk(True)\nOk([[id, amount], [ABC, 12.845]])',
      datetime: '2024-01-01T00:00:00Z'
    })) {
      const ref = readFileSync(resolve(root, lang, `stdlib-${module}.html`), 'utf8');
      const [, id, code] = ref.match(/<pre data-pg-example="([^"]+)"><code[^>]*>([^]*?)<\/code>/);
      assert.equal(catalog[id].code.trim(), code.replaceAll('&gt;', '>').trim());
      const result = await run(catalog[id].code);
      assert.equal(result.ok, true, result.stderr);
      assert.equal(result.stdout.trim(), output);
      if (module === 'context') {
        assert.deepEqual(JSON.parse(result.stderr), { level: 'info', message: 'cancelled', fields: { job: 'orders' } });
      }
    }
  }
  const expected = ['proved', 'proved', 'proved', 'bounded_pass', 'bounded_pass'];
  const table = catalog['macros-orders'].code;
  const orders = await run(table);
  assert.equal(orders.stdout.trim(), '700 True');
  assert.deepEqual(orders.kernels.map(k => k.status), expected);
  const broken = await run(table.replace('return $2', 'return $1'));
  assert.equal(broken.ok, false);
  assert.equal(broken.stage, 'verify');
  assert.ok(!broken.stdout);
  const result = await run(source);
  assert.equal(result.ok, true, result.stderr);
  assert.deepEqual(result.kernels.map(k => k.status), expected);
  assert.equal(result.stdout.trim(), '250: True, 900: False\nbalance=750 escrow=250 total=1000');

  const mutations = [
    ['acc.escrow + amt', 'acc.escrow + 1'],
    [/sync Ledger.reserve(\s+)sync Ledger.post/, 'sync Ledger.post$1sync Ledger.reserve'],
    [/\n +release audit_slot/, ''],
    ['a != b', 'a == b'],
    ['when self.credits == 0', 'when self.credits < 2']
  ];
  for (const [i, [before, after]] of mutations.entries()) {
    const bad = await run(source.replace(before, after));
    assert.equal(bad.stage, 'verify', bad.stderr);
    assert.equal(bad.ok, false);
    assert.ok(!bad.stdout);
    assert.deepEqual(bad.kernels.map(k => k.status), expected.map((s, j) => i === j ? 'failed' : s));
  }
}

const timeout = setTimeout(() => { throw new Error('Playground check timed out'); }, 180000);
check().finally(() => clearTimeout(timeout));
