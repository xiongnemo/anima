# Anima Extension for VS Code & Cursor

Zero-dependency language extension for Anima (`.anm`), backed by the built-in `anima lsp` server.

## Features
- Syntax highlighting for Anima declarations, SPARK contracts, FSP/LTS systems, Petri workflows, Alloy relational models, and distributed `protocol` blocks.
- Real-time diagnostics from all 5 formal verification kernels (`anima-spark`, `anima-lts`, `anima-petri`, `anima-rel`, `anima-dist`) with inline counterexamples.
- Hover documentation for functions, contracts, entities, machines, models, protocols, and `std.*` modules.
- Go-to-definition (including cross-file local `import "./foo.anm"` modules).
- Document symbol outline (`Ctrl+Shift+O` / `Cmd+Shift+O`).
- Auto-completion (keywords, local symbols, `alias.<symbol>` for imported modules, and `std.*`).

## Local Installation (No Marketplace Needed)

1. Build `anima` and put it on your `PATH` (or configure `"anima.serverPath"` in VS Code / Cursor Settings):
   ```powershell
   go build -o anima.exe ./cmd/anima
   ```
2. Install the extension locally (choose either option):
   - **Direct folder copy (no Node/npm required):**
     - **VS Code (Windows):** copy `editors/vscode` to `%USERPROFILE%\.vscode\extensions\anima-lang-0.1.0`
     - **Cursor (Windows):** copy `editors/vscode` to `%USERPROFILE%\.cursor\extensions\anima-lang-0.1.0`
     - **macOS / Linux:** copy `editors/vscode` to `~/.vscode/extensions/anima-lang-0.1.0` or `~/.cursor/extensions/anima-lang-0.1.0`
     - Reload VS Code / Cursor.
   - **Or package a `.vsix`:**
     ```bash
     cd editors/vscode
     npx @vscode/vsce package --no-dependencies
     code --install-extension anima-lang-0.1.0.vsix
     ```
