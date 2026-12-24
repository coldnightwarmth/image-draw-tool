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
- To recheck the full collection, use `node scripts/verify-brush-assets.mjs 6c214de`
  on a checkout with Git history. This downloads about 3.26 GB and checks the
  original Git blob IDs, new GIF checksums, CORS and MIME types, including legacy images.

The November 2026 additions include 4,500 animated brushes in 13 categories.
Their [source records](docs/brush-sources-2026-11.json) are keyed by the same
asset paths used in the catalogs. These records document provenance and do
not grant reuse rights. The drawing catalog has 7,570 GIFs, the generator
adds the existing 461 nu2 GIFs, and the photo index includes 8,010 matching
tiles. The 21 previously unindexed GIFs remain excluded from photo matching.
