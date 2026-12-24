// Run with Node 22+ from the project root. Pass a Git ref containing the
// original brushes to verify those Git blobs and the November additions.
import { execFileSync } from 'node:child_process';
import { createHash } from 'node:crypto';
import { strict as assert } from 'node:assert';
import { readFileSync } from 'node:fs';

globalThis.window = {};
await import('../brush-assets.js');
await import('../stock-brushes.js');
await import('../brush-metadata.js');
await import('../generator/nu2-brushes.js');
const { brushAssetRoot, encodeBrushAssetPath, STOCK_BRUSH_FOLDERS } = window;
const photo = JSON.parse(readFileSync('photo/data/stock-index.json', 'utf8'));
const catalog = new Set([
  ...STOCK_BRUSH_FOLDERS.flatMap(folder => folder.files),
  ...photo.assets.map(asset => asset.source)
].map(encodeBrushAssetPath));
const checks = new Map();
if (process.argv[2]) {
  const tree = execFileSync('git', ['ls-tree', '-rz', process.argv[2], 'brushes'], { encoding: 'utf8' });
  for (const record of tree.split('\0').filter(Boolean)) {
    const [meta, path] = record.split('\t');
    checks.set(encodeBrushAssetPath(path), meta.split(' ')[2]);
  }
  assert(checks.size, 'No brush files in supplied Git ref');
  const additions = JSON.parse(readFileSync('docs/brush-sources-2026-11.json', 'utf8'));
  for (const [key, { sha256 }] of Object.entries(additions)) {
    const path = encodeBrushAssetPath(key);
    assert.match(sha256, /^[0-9a-f]{64}$/);
    assert(catalog.has(path), 'Missing from catalog: ' + path);
    checks.set(path, sha256);
  }
  for (const path of catalog) assert(checks.has(path), 'Missing checksum: ' + path);
} else {
  for (const path of catalog) checks.set(path, null);
}

const origin = 'https://coldnightwarmth.github.io';
const entries = checks.entries();
let failed = 0;
async function check(path, hash) {
  const response = await fetch(new URL(path, brushAssetRoot), {
    method: hash ? 'GET' : 'HEAD',
    headers: { Origin: origin },
    signal: AbortSignal.timeout(90000)
  });
  assert.equal(response.status, 200);
  assert(['*', origin].includes(response.headers.get('access-control-allow-origin')), 'Missing CORS');
  assert.equal(response.headers.get('content-type')?.split(';')[0], 'image/' + path.split('.').pop().toLowerCase());
  if (hash) {
    const data = Buffer.from(await response.arrayBuffer());
    const actual = hash.length === 64
      ? createHash('sha256').update(data).digest('hex')
      : createHash('sha1').update('blob ' + data.length + '\0').update(data).digest('hex');
    assert.equal(actual, hash);
  }
}
async function worker() {
  for (const [path, hash] of entries) {
    for (let attempt = 0; attempt < 3; attempt++) {
      try {
        await check(path, hash);
        break;
      } catch (error) {
        if (attempt === 2) {
          console.error(path, error.message);
          failed++;
        } else {
          await new Promise(resolve => setTimeout(resolve, 1500 * (attempt + 1)));
        }
      }
    }
  }
}
await Promise.all(Array.from({ length: 6 }, worker));
console.log(checks.size + ' checked, ' + failed + ' failed');
if (failed) process.exitCode = 1;
