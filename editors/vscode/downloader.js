// Zero-dependency Anima binary resolver and GitHub Releases downloader.
// Resolution order:
//   1. Explicit user setting `anima.serverPath` (non-default)
//   2. `anima` / `anima.exe` already on PATH (e.g. Scoop, apt/dnf/apk, MacPorts, go build)
//   3. Cached binary in VS Code extension globalStorage (`<storageDir>/bin/anima[.exe]`)
//   4. Auto-download from GitHub Releases (verified against checksums_<tag>.txt SHA-256)

const crypto = require('crypto');
const cp = require('child_process');
const fs = require('fs');
const https = require('https');
const path = require('path');

const DEFAULT_REPO = 'xiongnemo/anima';
const MAX_REDIRECTS = 5;
const REQUEST_TIMEOUT_MS = 30000;
const MAX_TEXT_BYTES = 2 * 1024 * 1024;
const MAX_ARCHIVE_BYTES = 100 * 1024 * 1024;

function platformTarget(platform = process.platform, arch = process.arch) {
  let goos;
  switch (platform) {
    case 'win32':
      goos = 'windows';
      break;
    case 'linux':
      goos = 'linux';
      break;
    case 'darwin':
      goos = 'darwin';
      break;
    default:
      throw new Error(`Unsupported platform: ${platform}`);
  }

  let goarch;
  switch (arch) {
    case 'x64':
      goarch = 'amd64';
      break;
    case 'arm64':
      goarch = 'arm64';
      break;
    default:
      throw new Error(`Unsupported architecture: ${arch}`);
  }

  const ext = goos === 'windows' ? '.zip' : '.tar.gz';
  const binaryName = goos === 'windows' ? 'anima.exe' : 'anima';
  return { goos, goarch, ext, binaryName };
}

function assetNameForTag(tag, target) {
  return `anima_${tag}_${target.goos}_${target.goarch}${target.ext}`;
}

function checksumsNameForTag(tag) {
  return `checksums_${tag}.txt`;
}

function selectRelease(releases, target, channel = 'auto') {
  if (!Array.isArray(releases)) return null;

  const hasAssets = (rel) => {
    if (!rel || rel.draft || !rel.tag_name || !Array.isArray(rel.assets)) return false;
    const wantArchive = assetNameForTag(rel.tag_name, target);
    const wantSums = checksumsNameForTag(rel.tag_name);
    const archiveAsset = rel.assets.find((a) => a && a.name === wantArchive && a.browser_download_url);
    const sumsAsset = rel.assets.find((a) => a && a.name === wantSums && a.browser_download_url);
    return Boolean(archiveAsset && sumsAsset);
  };

  const candidates = releases.filter(hasAssets);
  let chosen = null;
  if (channel === 'stable') {
    chosen = candidates.find((r) => !r.prerelease) || null;
  } else if (channel === 'nightly') {
    chosen = candidates.find((r) => r.prerelease) || null;
  } else {
    // 'auto': prefer latest stable release if one exists, otherwise latest nightly prerelease.
    chosen = candidates.find((r) => !r.prerelease) || candidates[0] || null;
  }
  if (!chosen) return null;

  const wantArchive = assetNameForTag(chosen.tag_name, target);
  const wantSums = checksumsNameForTag(chosen.tag_name);
  return {
    tag: chosen.tag_name,
    prerelease: Boolean(chosen.prerelease),
    archiveName: wantArchive,
    archiveUrl: chosen.assets.find((a) => a.name === wantArchive).browser_download_url,
    checksumsName: wantSums,
    checksumsUrl: chosen.assets.find((a) => a.name === wantSums).browser_download_url,
  };
}

function parseChecksum(checksumsText, filename) {
  const lines = String(checksumsText || '').split(/\r?\n/);
  for (const raw of lines) {
    const line = raw.trim();
    if (!line) continue;
    const match = /^([0-9a-fA-F]{64})\s+\*?(.+)$/.exec(line);
    if (!match) continue;
    const [, hash, name] = match;
    if (name.trim() === filename) {
      return hash.toLowerCase();
    }
  }
  return null;
}

function sha256Buffer(buf) {
  return crypto.createHash('sha256').update(buf).digest('hex').toLowerCase();
}

function isExecutableFile(filePath, platform = process.platform) {
  try {
    const stat = fs.statSync(filePath);
    if (!stat.isFile()) return false;
    if (platform === 'win32') return true;
    fs.accessSync(filePath, fs.constants.X_OK);
    return true;
  } catch (_) {
    return false;
  }
}

function findOnPath(binaryName, envPath = process.env.PATH || '', platform = process.platform) {
  if (!envPath) return null;
  const sep = platform === 'win32' ? ';' : ':';
  const dirs = envPath.split(sep).filter(Boolean);
  for (const dir of dirs) {
    const cleaned = dir.replace(/^"|"$/g, '');
    const candidate = path.join(cleaned, binaryName);
    if (isExecutableFile(candidate, platform)) {
      return candidate;
    }
  }
  return null;
}

function cachedBinaryPath(storageDir, platform = process.platform) {
  const binName = platform === 'win32' ? 'anima.exe' : 'anima';
  return path.join(storageDir, 'bin', binName);
}

function fetchHttpsBuffer(urlString, maxBytes, redirectsLeft = MAX_REDIRECTS) {
  return new Promise((resolve, reject) => {
    let parsed;
    try {
      parsed = new URL(urlString);
    } catch (err) {
      reject(new Error(`Invalid URL: ${urlString}`));
      return;
    }
    if (parsed.protocol !== 'https:') {
      reject(new Error(`Refusing non-HTTPS URL: ${urlString}`));
      return;
    }

    const req = https.get(
      parsed,
      {
        headers: {
          'User-Agent': 'anima-vscode',
          Accept: 'application/vnd.github+json',
        },
        timeout: REQUEST_TIMEOUT_MS,
      },
      (res) => {
        const status = res.statusCode || 0;
        if ([301, 302, 303, 307, 308].includes(status) && res.headers.location) {
          res.resume();
          if (redirectsLeft <= 0) {
            reject(new Error(`Too many redirects fetching ${urlString}`));
            return;
          }
          const nextUrl = new URL(res.headers.location, parsed).toString();
          fetchHttpsBuffer(nextUrl, maxBytes, redirectsLeft - 1).then(resolve, reject);
          return;
        }
        if (status < 200 || status >= 300) {
          res.resume();
          reject(new Error(`HTTP ${status} fetching ${urlString}`));
          return;
        }

        const chunks = [];
        let total = 0;
        res.on('data', (chunk) => {
          total += chunk.length;
          if (total > maxBytes) {
            req.destroy(new Error(`Response exceeded ${maxBytes} bytes limit`));
            return;
          }
          chunks.push(chunk);
        });
        res.on('end', () => resolve(Buffer.concat(chunks)));
        res.on('error', reject);
      }
    );

    req.on('timeout', () => {
      req.destroy(new Error(`Timed out fetching ${urlString}`));
    });
    req.on('error', reject);
  });
}

function execFileAsync(file, args) {
  return new Promise((resolve, reject) => {
    cp.execFile(file, args, { windowsHide: true }, (err, stdout, stderr) => {
      if (err) {
        reject(new Error(`${file} failed: ${stderr || err.message}`));
        return;
      }
      resolve({ stdout, stderr });
    });
  });
}

function findFileRecursive(dir, filename) {
  const entries = fs.readdirSync(dir, { withFileTypes: true });
  for (const ent of entries) {
    const full = path.join(dir, ent.name);
    if (ent.isFile() && ent.name === filename) return full;
    if (ent.isDirectory()) {
      const found = findFileRecursive(full, filename);
      if (found) return found;
    }
  }
  return null;
}

async function extractArchive(archivePath, destDir, goos) {
  if (goos === 'windows') {
    try {
      await execFileAsync('tar.exe', ['-xf', archivePath, '-C', destDir]);
      return;
    } catch (_) {
      await execFileAsync('powershell.exe', [
        '-NoProfile',
        '-NonInteractive',
        '-Command',
        `Expand-Archive -LiteralPath '${archivePath.replace(/'/g, "''")}' -DestinationPath '${destDir.replace(/'/g, "''")}' -Force`,
      ]);
      return;
    }
  }
  await execFileAsync('tar', ['-xzf', archivePath, '-C', destDir]);
}

async function resolveRelease({ repo = DEFAULT_REPO, target, channel = 'auto', fetchJson }) {
  const getJson =
    fetchJson ||
    (async (url) => {
      const buf = await fetchHttpsBuffer(url, MAX_TEXT_BYTES);
      return JSON.parse(buf.toString('utf8'));
    });

  // For 'stable' and 'auto', query /releases/latest first so a stable release
  // is still found even after >20 newer nightly prereleases.
  if (channel === 'stable' || channel === 'auto') {
    const latestUrl = `https://api.github.com/repos/${repo}/releases/latest`;
    try {
      const latest = await getJson(latestUrl);
      const selected = selectRelease([latest], target, 'stable');
      if (selected) return selected;
    } catch (err) {
      // 404 means no non-prerelease exists yet; only fail immediately if non-404 on 'stable'.
      if (!/HTTP 404\b/.test(String(err && err.message))) {
        throw err;
      }
    }
    if (channel === 'stable') {
      return null;
    }
  }

  const listUrl = `https://api.github.com/repos/${repo}/releases?per_page=20`;
  const releases = await getJson(listUrl);
  return selectRelease(releases, target, channel);
}

async function downloadLatestBinary({
  storageDir,
  repo = DEFAULT_REPO,
  channel = 'auto',
  platform = process.platform,
  arch = process.arch,
  log = () => {},
  beforeInstall = null,
}) {
  const target = platformTarget(platform, arch);
  log(`[anima-lsp] checking releases (${channel}) for ${repo}`);

  const selected = await resolveRelease({ repo, target, channel });
  if (!selected) {
    throw new Error(
      `No matching Anima release found for ${target.goos}/${target.goarch} (channel=${channel}).`
    );
  }

  log(`[anima-lsp] downloading ${selected.archiveName} (${selected.tag})...`);
  const [sumsBuf, archiveBuf] = await Promise.all([
    fetchHttpsBuffer(selected.checksumsUrl, MAX_TEXT_BYTES),
    fetchHttpsBuffer(selected.archiveUrl, MAX_ARCHIVE_BYTES),
  ]);

  const expectedHash = parseChecksum(sumsBuf.toString('utf8'), selected.archiveName);
  if (!expectedHash) {
    throw new Error(`Checksum entry for ${selected.archiveName} not found in ${selected.checksumsName}`);
  }
  const actualHash = sha256Buffer(archiveBuf);
  if (actualHash !== expectedHash) {
    throw new Error(
      `SHA-256 mismatch for ${selected.archiveName}: expected ${expectedHash}, got ${actualHash}`
    );
  }
  log(`[anima-lsp] SHA-256 verified (${actualHash.slice(0, 12)}...)`);

  const binDir = path.join(storageDir, 'bin');
  fs.mkdirSync(binDir, { recursive: true });
  const tmpDir = fs.mkdtempSync(path.join(storageDir, 'dl-'));
  try {
    const archivePath = path.join(tmpDir, selected.archiveName);
    const extractDir = path.join(tmpDir, 'extract');
    fs.mkdirSync(extractDir, { recursive: true });
    fs.writeFileSync(archivePath, archiveBuf);

    await extractArchive(archivePath, extractDir, target.goos);
    const extractedBin = findFileRecursive(extractDir, target.binaryName);
    if (!extractedBin) {
      throw new Error(`Archive ${selected.archiveName} did not contain ${target.binaryName}`);
    }

    const finalPath = path.join(binDir, target.binaryName);
    if (typeof beforeInstall === 'function') {
      await beforeInstall(finalPath);
    }
    if (fs.existsSync(finalPath)) {
      fs.unlinkSync(finalPath);
    }
    fs.copyFileSync(extractedBin, finalPath);
    if (target.goos !== 'windows') {
      fs.chmodSync(finalPath, 0o755);
    }
    fs.writeFileSync(path.join(binDir, 'version.txt'), `${selected.tag}\n`, 'utf8');
    return { binaryPath: finalPath, tag: selected.tag };
  } finally {
    fs.rmSync(tmpDir, { recursive: true, force: true });
  }
}

module.exports = {
  DEFAULT_REPO,
  platformTarget,
  assetNameForTag,
  checksumsNameForTag,
  selectRelease,
  resolveRelease,
  parseChecksum,
  sha256Buffer,
  isExecutableFile,
  findOnPath,
  cachedBinaryPath,
  downloadLatestBinary,
};
