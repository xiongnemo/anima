const assert = require('assert');
const fs = require('fs');
const os = require('os');
const path = require('path');
const dl = require('./downloader');

// 1. Platform/arch mapping
assert.deepStrictEqual(dl.platformTarget('win32', 'x64'), {
  goos: 'windows',
  goarch: 'amd64',
  ext: '.zip',
  binaryName: 'anima.exe',
});
assert.deepStrictEqual(dl.platformTarget('linux', 'arm64'), {
  goos: 'linux',
  goarch: 'arm64',
  ext: '.tar.gz',
  binaryName: 'anima',
});
assert.deepStrictEqual(dl.platformTarget('darwin', 'arm64'), {
  goos: 'darwin',
  goarch: 'arm64',
  ext: '.tar.gz',
  binaryName: 'anima',
});
assert.throws(() => dl.platformTarget('freebsd', 'x64'), /Unsupported platform/);
assert.throws(() => dl.platformTarget('linux', 'ia32'), /Unsupported architecture/);

// 2. Release selection (auto, stable, nightly)
const winTarget = dl.platformTarget('win32', 'x64');
const releases = [
  {
    tag_name: 'v0.0.99-main-abcdef012345',
    draft: false,
    prerelease: true,
    assets: [
      { name: 'anima_v0.0.99-main-abcdef012345_windows_amd64.zip', browser_download_url: 'https://example/nightly.zip' },
      { name: 'checksums_v0.0.99-main-abcdef012345.txt', browser_download_url: 'https://example/nightly.sums' },
    ],
  },
  {
    tag_name: 'v0.1.0',
    draft: false,
    prerelease: false,
    assets: [
      { name: 'anima_v0.1.0_windows_amd64.zip', browser_download_url: 'https://example/stable.zip' },
      { name: 'checksums_v0.1.0.txt', browser_download_url: 'https://example/stable.sums' },
    ],
  },
];

assert.strictEqual(dl.selectRelease(releases, winTarget, 'auto').tag, 'v0.1.0');
assert.strictEqual(dl.selectRelease(releases, winTarget, 'stable').tag, 'v0.1.0');
assert.strictEqual(dl.selectRelease(releases, winTarget, 'nightly').tag, 'v0.0.99-main-abcdef012345');

// When only nightly prereleases exist, 'auto' falls back to nightly.
assert.strictEqual(dl.selectRelease([releases[0]], winTarget, 'auto').tag, 'v0.0.99-main-abcdef012345');
assert.strictEqual(dl.selectRelease([releases[0]], winTarget, 'stable'), null);

// 3. Checksum parsing & SHA-256 verification
const content = Buffer.from('hello anima\n', 'utf8');
const hash = dl.sha256Buffer(content);
const sumsText = [
  `${'0'.repeat(64)}  other.tar.gz`,
  `${hash}  anima_v0.1.0_windows_amd64.zip`,
  `${hash} *anima_v0.1.0_linux_amd64.tar.gz`,
].join('\n');
assert.strictEqual(dl.parseChecksum(sumsText, 'anima_v0.1.0_windows_amd64.zip'), hash);
assert.strictEqual(dl.parseChecksum(sumsText, 'anima_v0.1.0_linux_amd64.tar.gz'), hash);
assert.strictEqual(dl.parseChecksum(sumsText, 'missing.zip'), null);

// 4. PATH lookup
const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), 'anima-vscode-test-'));
try {
  const fakeBin = path.join(tmpDir, 'anima');
  fs.writeFileSync(fakeBin, '#!/bin/sh\n');
  fs.chmodSync(fakeBin, 0o755);
  assert.strictEqual(dl.findOnPath('anima', tmpDir, 'linux'), fakeBin);
  assert.strictEqual(dl.findOnPath('nonexistent-bin', tmpDir, 'linux'), null);
} finally {
  fs.rmSync(tmpDir, { recursive: true, force: true });
}

// 5. resolveRelease finds latest stable even after >20 nightlies
(async () => {
  const manyNightlies = Array.from({ length: 25 }, (_, i) => ({
    tag_name: `v0.1.${100 - i}-main-abcdef012345`,
    draft: false,
    prerelease: true,
    assets: [
      { name: `anima_v0.1.${100 - i}-main-abcdef012345_windows_amd64.zip`, browser_download_url: 'https://example/n.zip' },
      { name: `checksums_v0.1.${100 - i}-main-abcdef012345.txt`, browser_download_url: 'https://example/n.txt' },
    ],
  }));
  const mockFetchWithStable = async (url) => {
    if (url.endsWith('/releases/latest')) return releases[1];
    return manyNightlies.slice(0, 20);
  };
  const autoPicked = await dl.resolveRelease({ target: winTarget, channel: 'auto', fetchJson: mockFetchWithStable });
  assert.strictEqual(autoPicked.tag, 'v0.1.0');
  const stablePicked = await dl.resolveRelease({ target: winTarget, channel: 'stable', fetchJson: mockFetchWithStable });
  assert.strictEqual(stablePicked.tag, 'v0.1.0');
  const nightlyPicked = await dl.resolveRelease({ target: winTarget, channel: 'nightly', fetchJson: mockFetchWithStable });
  assert.strictEqual(nightlyPicked.tag, 'v0.1.100-main-abcdef012345');

  const mockFetchNoStable = async (url) => {
    if (url.endsWith('/releases/latest')) throw new Error('HTTP 404 fetching latest');
    return manyNightlies.slice(0, 20);
  };
  const autoFallback = await dl.resolveRelease({ target: winTarget, channel: 'auto', fetchJson: mockFetchNoStable });
  assert.strictEqual(autoFallback.tag, 'v0.1.100-main-abcdef012345');
  const stableNone = await dl.resolveRelease({ target: winTarget, channel: 'stable', fetchJson: mockFetchNoStable });
  assert.strictEqual(stableNone, null);

  // If /releases/latest is missing this platform's asset, stable mode falls back to the releases list.
  const mockFetchPartialLatest = async (url) => {
    if (url.endsWith('/releases/latest')) {
      return { tag_name: 'v0.2.0', draft: false, prerelease: false, assets: [] };
    }
    return [releases[0], releases[1]];
  };
  const stableFallback = await dl.resolveRelease({ target: winTarget, channel: 'stable', fetchJson: mockFetchPartialLatest });
  assert.strictEqual(stableFallback.tag, 'v0.1.0');

  console.log('editors/vscode/test_downloader.js: ALL PASS');
})().catch((err) => {
  console.error(err);
  process.exit(1);
});
