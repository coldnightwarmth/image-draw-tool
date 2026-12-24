// Catalog paths are relative to the site root. Git stores NFC names even
// when a catalog was generated from decomposed filenames on macOS.
window.brushAssetRoot = "https://gifbrush-assets.meinong.workers.dev/";
window.encodeBrushAssetPath = function (source) {
  return String(source).normalize("NFC").split("/").map(encodeURIComponent).join("/");
};
