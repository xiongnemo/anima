# Anima Extension for VS Code & Cursor

Zero-dependency language extension for Anima (`.anm`), backed by the built-in `anima lsp` server.

## Features
- Syntax highlighting for Anima declarations, SPARK contracts, FSP/LTS systems, Petri workflows, Alloy relational models, distributed `protocol` blocks, multiline strings (`"""..."""` / `'''...'''`), f-string `{expr}` interpolation, and `##` / `##!` doc comments (with automatic Enter continuation).
- Real-time diagnostics from all 5 formal verification kernels (`anima-spark`, `anima-lts`, `anima-petri`, `anima-rel`, `anima-dist`) and `anima-lint` static checks (W001–W011), with inline counterexamples and safe Quick Fixes.
- Hover documentation rendering `##` / `##!` Markdown doc comments alongside signatures and contracts.
- Intelligent auto-completion (keywords, local variables, `entity` fields, handle/collection methods, `std.*` modules, package/relative imports, and snippets) plus Signature Help and Inlay Hints.
- Full navigation & refactoring: Go-to-definition (including `anima.toml` packages and relative `import` modules), Find References, cross-file Rename, Document Symbols, Workspace Symbols, Document Highlights, Folding Ranges, and Document Formatting (`anima fmt`).
- Automatic `anima` binary resolution: uses `"anima.serverPath"` if configured, otherwise `anima` on `PATH` (e.g. Scoop / `package.anzupop.com` / `go build`), otherwise auto-downloads the latest GitHub Release binary (SHA-256 verified against `checksums_<tag>.txt`).

## Installation (No Marketplace Needed)

1. Download `anima-lang-<version>.vsix` from [GitHub Releases](https://github.com/xiongnemo/anima/releases) (or package locally with `npx @vscode/vsce package --no-dependencies` inside `editors/vscode`).
2. Install it into VS Code or Cursor:
   ```bash
   code --install-extension anima-lang-*.vsix
   # or for Cursor:
   cursor --install-extension anima-lang-*.vsix
   ```
3. Open any `.anm` file. If `anima` is already on your `PATH`, the extension uses it directly; otherwise it automatically downloads the matching platform binary from GitHub Releases into VS Code's extension storage.
4. Run **Anima: Update Anima Binary** from the Command Palette at any time to refresh the cached binary.
