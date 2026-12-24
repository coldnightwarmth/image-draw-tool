const cors = {
  "Access-Control-Allow-Origin": "*",
  "Access-Control-Allow-Methods": "GET, HEAD, OPTIONS",
  "Access-Control-Expose-Headers": "ETag",
  "X-Content-Type-Options": "nosniff"
};

export default {
  async fetch(request, env, ctx) {
    const { method } = request;
    if (method === "OPTIONS") return new Response(null, { status: 204, headers: cors });
    if (method !== "GET" && method !== "HEAD") {
      return new Response(null, { status: 405, headers: { ...cors, Allow: "GET, HEAD, OPTIONS" } });
    }
    const url = new URL(request.url);
    let key;
    try {
      key = decodeURIComponent(url.pathname.slice(1)).normalize("NFC");
    } catch {
      return new Response(null, { status: 400, headers: cors });
    }
    if (!/^brushes\/[^/]+\/[^/]+\.(gif|webp|png)$/i.test(key)) {
      return new Response(null, { status: 404, headers: cors });
    }

    // A GIF can have several client URLs to restart its animation. Keep a
    // single edge copy per object. Publish changed images under new keys.
    url.search = "";
    url.pathname = key.split("/").map(encodeURIComponent).join("/");
    const cache = caches.default;
    const cached = await cache.match(url.href);
    let headers, body, size;
    if (cached) {
      headers = new Headers(cached.headers);
      body = cached.body;
    } else {
      const object = method === "HEAD" ? await env.BRUSHES.head(key) : await env.BRUSHES.get(key);
      if (!object) return new Response(null, { status: 404, headers: cors });
      headers = new Headers(cors);
      object.writeHttpMetadata(headers);
      headers.set("ETag", object.httpEtag);
      headers.set("Content-Length", String(object.size));
      headers.set("Cache-Control", "public, max-age=2592000, immutable");
      body = object.body;
      size = object.size;
    }
    if (request.headers.get("If-None-Match") === headers.get("ETag")) {
      headers.delete("Content-Length");
      return new Response(null, { status: 304, headers });
    }
    const response = new Response(method === "HEAD" ? null : body, { headers });
    // Stream large originals directly to avoid buffering two large copies.
    if (!cached && method === "GET" && size <= 8 * 1024 * 1024) {
      ctx.waitUntil(cache.put(url.href, response.clone()).catch(error => console.warn(error.message)));
    }
    return response;
  }
};
