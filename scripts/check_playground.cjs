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

async function check() {
  const msg = await ready;
  assert.equal(msg.type, 'ready', msg.error);
  assert.equal(msg.schema, 'anima.diagnostics/v2');
  const catalog = JSON.parse(readFileSync(asset(controller.match(/'(\.\/examples\.json[^']*)'/)[1]), 'utf8'));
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
  for (const page of ['stdlib.html', 'zh/stdlib.html']) {
    const ref = readFileSync(resolve(root, page), 'utf8');
    const code = ref.match(/id="argparse"[^]*?<code data-lang="anima">([^]*?)<\/code>/)[1].replaceAll('&gt;', '>');
    const parsed = await run(code);
    assert.equal(parsed.ok, true, parsed.stderr);
    assert.equal(parsed.stdout.trim(), 'data.txt 3 True');
    const text = await run(ref.match(/id="strings"[^]*?<code data-lang="anima">([^]*?)<\/code>/)[1].replaceAll('&gt;', '>'));
    assert.equal(text.ok, true, text.stderr);
    assert.equal(text.stdout.trim(), 'A//中 Ok(2)\nErr(invalid UTF-8)');
    for (const [section, outputs] of Object.entries({
      collections: ['Some(A) [-2, 1, 10]'],
      context: ['True'],
      data: ['12.84\nOk(True)\nOk([[id, amount], [ABC, 12.845]])', '2024-01-01T00:00:00Z']
    })) {
      const block = ref.split(`id="${section}"`)[1].split('</section>')[0];
      const examples = [...block.matchAll(/<code data-lang="anima">([^]*?)<\/code>/g)];
      assert.equal(examples.length, outputs.length, section);
      for (const [i, example] of examples.entries()) {
        const result = await run(example[1].replaceAll('&gt;', '>'));
        assert.equal(result.ok, true, result.stderr);
        assert.equal(result.stdout.trim(), outputs[i]);
        if (section === 'context') {
          assert.deepEqual(JSON.parse(result.stderr), { level: 'info', message: 'cancelled', fields: { job: 'orders' } });
        }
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
