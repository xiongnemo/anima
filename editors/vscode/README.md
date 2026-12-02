# Anima Extension for VS Code & Cursor

Zero-dependency language extension for Anima (`.anm`), backed by the built-in `anima lsp` server.

## Features
- Syntax highlighting for Anima declarations, SPARK contracts, FSP/LTS systems, Petri workflows, Alloy relational models, and distributed `protocol` blocks.
- Real-time diagnostics from all 5 formal verification kernels (`anima-spark`, `anima-lts`, `anima-petri`, `anima-rel`, `anima-dist`) with inline counterexamples.
- Hover documentation for functions, contracts, entities, machines, models, protocols, and `std.*` modules.
- Go-to-definition (including cross-file local `import "./foo.anm"` modules).
- Document symbol outline (`Ctrl+Shift+O` / `Cmd+Shift+O`).
- Auto-completion (keywords, local symbols, `alias.<symbol>` for imported modules, and `std.*`).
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
