import { strict as assert } from "node:assert";
import test from "node:test";
import worker from "./worker.mjs";

test("read-only public brush delivery, Unicode paths, shared cache and validators", async () => {
  const store = new Map();
  globalThis.caches = { default: {
    match: key => store.get(key)?.clone(),
    put: async (key, response) => store.set(key, response)
  } };
  const calls = [];
  const lookup = key => {
    calls.push(key);
    if (key !== "brushes/garden/çiçek.gif") return null;
    return {
      size: 6, body: "GIF89a", httpEtag: '"test"',
      writeHttpMetadata: headers => headers.set("Content-Type", "image/gif")
    };
  };
  const env = { BRUSHES: { get: lookup, head: lookup } };
  const request = (path, method = "GET", headers = {}) => worker.fetch(
    new Request("https://example.com/" + path, { method, headers }), env, { waitUntil() {} }
  );
  const key = "brushes/garden/çiçek.gif";
  assert.equal((await request(key, "DELETE")).status, 405);
  assert.equal((await request(key, "OPTIONS")).status, 204);
  assert.equal((await request("private/file.gif")).status, 404);
  assert.equal((await request("brushes/garden/%zz.gif")).status, 400);
  assert.equal(calls.length, 0);
  const head = await request(key, "HEAD");
  assert.equal(head.body, null);
  assert.equal(head.headers.get("content-length"), "6");
  const image = await request(key.normalize("NFD") + "?brushv=one");
  assert.equal(image.headers.get("access-control-allow-origin"), "*");
  assert.equal(image.headers.get("content-type"), "image/gif");
  assert.equal(await image.text(), "GIF89a");
  assert.equal(await (await request(key + "?generatorv=two")).text(), "GIF89a");
  assert.equal((await request(key, "GET", { "If-None-Match": '"test"' })).status, 304);
  assert.deepEqual(calls, [key, key]);
  assert.equal((await request("brushes/garden/missing.gif")).status, 404);
});
