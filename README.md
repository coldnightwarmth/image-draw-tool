https://coldnightwarmth.github.io/image-draw-tool/

Composition generator: https://coldnightwarmth.github.io/image-draw-tool/generator/

Photo collage builder: `/photo/` (see [photo documentation](docs/photo.md)).

## Brush storage

The site loads published brushes from the Cloudflare R2 bucket `gifbrush-assets`
through the read-only [asset Worker](infra/brush-worker/worker.mjs). The root
URL is in [brush-assets.js](brush-assets.js). Keep catalog keys relative
(`brushes/category/filename.gif`) so favorites and saved compositions remain
portable. The drawing, generator and photo catalogs are separate.

Upload public images with NFC-normalized object keys and the correct image
Content-Type before referencing them in a catalog. Use a new filename for
changed bytes because browsers cache each URL for 30 days. Keep prior keys
available for saved projects. The Worker only serves GIF, WebP and PNG files
one folder below `brushes/`. Local maintenance scripts that scan the filesystem
still need a local copy of the brushes.

- Test the Worker with `node --test infra/brush-worker/worker.test.mjs`.
- Deploy Worker changes with `wrangler deploy --config infra/brush-worker/wrangler.toml`.
- Check public catalog URLs with `node scripts/verify-brush-assets.mjs`.
- To recheck the original migration, use `node scripts/verify-brush-assets.mjs 6c214de`
  on a checkout with Git history. This downloads about 2 GB and checks the
  original Git blob IDs, CORS and MIME types, including legacy images.
