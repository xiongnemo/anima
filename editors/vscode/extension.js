// Zero-dependency VS Code / Cursor LSP client for `anima lsp`.
const vscode = require('vscode');
const cp = require('child_process');
const downloader = require('./downloader');

let client = null;
let diagCollection = null;
let outputChannel = null;
let extensionContext = null;

class AnimaLSPClient {
  constructor(serverPath, output) {
    this.serverPath = serverPath;
    this.output = output;
    this.proc = null;
    this.nextId = 1;
    this.pending = new Map();
    this.buffer = Buffer.alloc(0);
    this.ready = false;
  }

  start() {
    this.output.appendLine(`[anima-lsp] starting: ${this.serverPath} lsp`);
    this.proc = cp.spawn(this.serverPath, ['lsp'], { stdio: ['pipe', 'pipe', 'pipe'] });

    this.proc.stdout.on('data', (chunk) => this._onData(chunk));
    this.proc.stderr.on('data', (chunk) => {
      this.output.appendLine(`[anima-lsp stderr] ${chunk.toString('utf8').trimEnd()}`);
    });
    this.proc.on('error', (err) => {
      this.output.appendLine(`[anima-lsp error] ${err.message}`);
      vscode.window.showErrorMessage(
        `Failed to start "${this.serverPath} lsp": ${err.message}. Set "anima.serverPath" or run "Anima: Update Anima Binary".`
      );
    });
    this.proc.on('exit', (code) => {
      this.output.appendLine(`[anima-lsp] exited with code ${code}`);
      this.ready = false;
      for (const [, { reject }] of this.pending) {
        reject(new Error('anima lsp exited'));
      }
      this.pending.clear();
    });

    const rootUri =
      vscode.workspace.workspaceFolders && vscode.workspace.workspaceFolders.length > 0
        ? vscode.workspace.workspaceFolders[0].uri.toString()
        : '';

    return this.request('initialize', { rootUri }).then(() => {
      this.notify('initialized', {});
      this.ready = true;
      for (const doc of vscode.workspace.textDocuments) {
        if (doc.languageId === 'anima') {
          this.didOpen(doc);
        }
      }
    });
  }

  stop() {
    if (!this.proc) return;
    try {
      this.notify('exit', {});
      this.proc.kill();
    } catch (_) {
      // ignore
    }
    this.proc = null;
    this.ready = false;
  }

  _send(payload) {
    if (!this.proc || !this.proc.stdin.writable) return;
    const body = Buffer.from(JSON.stringify(payload), 'utf8');
    const header = Buffer.from(`Content-Length: ${body.length}\r\n\r\n`, 'utf8');
    this.proc.stdin.write(Buffer.concat([header, body]));
  }

  request(method, params) {
    const id = this.nextId++;
    return new Promise((resolve, reject) => {
      this.pending.set(id, { resolve, reject });
      this._send({ jsonrpc: '2.0', id, method, params });
    });
  }

  notify(method, params) {
    this._send({ jsonrpc: '2.0', method, params });
  }

  _onData(chunk) {
    this.buffer = Buffer.concat([this.buffer, chunk]);
    while (true) {
      const headerEnd = this.buffer.indexOf('\r\n\r\n');
      if (headerEnd === -1) return;
      const headerStr = this.buffer.slice(0, headerEnd).toString('ascii');
      const match = /Content-Length:\s*(\d+)/i.exec(headerStr);
      if (!match) {
        this.buffer = this.buffer.slice(headerEnd + 4);
        continue;
      }
      const length = parseInt(match[1], 10);
      const totalLen = headerEnd + 4 + length;
      if (this.buffer.length < totalLen) return;
      const bodyStr = this.buffer.slice(headerEnd + 4, totalLen).toString('utf8');
      this.buffer = this.buffer.slice(totalLen);
      try {
        this._handleMessage(JSON.parse(bodyStr));
      } catch (err) {
        this.output.appendLine(`[anima-lsp parse error] ${err.message}`);
      }
    }
  }

  _handleMessage(msg) {
    if (typeof msg.id !== 'undefined' && this.pending.has(msg.id)) {
      const { resolve, reject } = this.pending.get(msg.id);
      this.pending.delete(msg.id);
      if (msg.error) reject(new Error(msg.error.message || 'LSP error'));
      else resolve(msg.result);
      return;
    }
    if (msg.method === 'textDocument/publishDiagnostics' && msg.params) {
      const uri = vscode.Uri.parse(msg.params.uri);
      const diags = (msg.params.diagnostics || []).map((d) => {
        const range = new vscode.Range(
          new vscode.Position(d.range.start.line, d.range.start.character),
          new vscode.Position(d.range.end.line, d.range.end.character)
        );
        const sev =
          d.severity === 2
            ? vscode.DiagnosticSeverity.Warning
            : d.severity === 3
            ? vscode.DiagnosticSeverity.Information
            : d.severity === 4
            ? vscode.DiagnosticSeverity.Hint
            : vscode.DiagnosticSeverity.Error;
        const vd = new vscode.Diagnostic(range, d.message, sev);
        vd.source = d.source || 'anima';
        if (d.code) vd.code = d.code;
        return vd;
      });
      diagCollection.set(uri, diags);
    }
  }

  didOpen(doc) {
    this.notify('textDocument/didOpen', {
      textDocument: {
        uri: doc.uri.toString(),
        languageId: doc.languageId,
        version: doc.version,
        text: doc.getText(),
      },
    });
  }

  didChange(doc) {
    this.notify('textDocument/didChange', {
      textDocument: { uri: doc.uri.toString(), version: doc.version },
      contentChanges: [{ text: doc.getText() }],
    });
  }

  didSave(doc) {
    this.notify('textDocument/didSave', {
      textDocument: { uri: doc.uri.toString() },
      text: doc.getText(),
    });
  }

  didClose(doc) {
    this.notify('textDocument/didClose', {
      textDocument: { uri: doc.uri.toString() },
    });
  }
}

function toVSCodeSymbolKind(k) {
  const map = {
    2: vscode.SymbolKind.Module,
    3: vscode.SymbolKind.Namespace,
    5: vscode.SymbolKind.Class,
    6: vscode.SymbolKind.Method,
    7: vscode.SymbolKind.Property,
    8: vscode.SymbolKind.Field,
    10: vscode.SymbolKind.Enum,
    11: vscode.SymbolKind.Interface,
    12: vscode.SymbolKind.Function,
    13: vscode.SymbolKind.Variable,
    23: vscode.SymbolKind.Struct,
    24: vscode.SymbolKind.Event,
  };
  return map[k] || vscode.SymbolKind.Variable;
}

function toVSCodeCompletionKind(k) {
  const map = {
    2: vscode.CompletionItemKind.Method,
    3: vscode.CompletionItemKind.Function,
    5: vscode.CompletionItemKind.Field,
    6: vscode.CompletionItemKind.Variable,
    7: vscode.CompletionItemKind.Class,
    9: vscode.CompletionItemKind.Module,
    14: vscode.CompletionItemKind.Keyword,
    15: vscode.CompletionItemKind.Snippet,
    22: vscode.CompletionItemKind.Struct,
  };
  return map[k] || vscode.CompletionItemKind.Text;
}

function convertSymbol(s) {
  const r = new vscode.Range(
    new vscode.Position(s.range.start.line, s.range.start.character),
    new vscode.Position(s.range.end.line, s.range.end.character)
  );
  const sr = new vscode.Range(
    new vscode.Position(s.selectionRange.start.line, s.selectionRange.start.character),
    new vscode.Position(s.selectionRange.end.line, s.selectionRange.end.character)
  );
  const ds = new vscode.DocumentSymbol(s.name, s.detail || '', toVSCodeSymbolKind(s.kind), r, sr);
  if (Array.isArray(s.children)) {
    ds.children = s.children.map(convertSymbol);
  }
  return ds;
}

function getAppSetting(key, fallback) {
  const cfg = vscode.workspace.getConfiguration('anima');
  const inspected = cfg.inspect(key);
  if (!inspected) return fallback;
  if (typeof inspected.globalValue !== 'undefined') return inspected.globalValue;
  if (typeof inspected.defaultValue !== 'undefined') return inspected.defaultValue;
  return fallback;
}

function isCustomServerPath(configured) {
  return Boolean(configured && configured !== 'anima' && configured !== 'anima.exe');
}

async function resolveServerPath(forceDownload = false, beforeInstall = null) {
  const configured = getAppSetting('serverPath', 'anima');
  if (isCustomServerPath(configured)) {
    outputChannel.appendLine(`[anima-lsp] using configured anima.serverPath: ${configured}`);
    return configured;
  }

  const binName = process.platform === 'win32' ? 'anima.exe' : 'anima';
  if (!forceDownload) {
    const onPath = downloader.findOnPath(binName);
    if (onPath) {
      outputChannel.appendLine(`[anima-lsp] using anima from PATH: ${onPath}`);
      return onPath;
    }
  }

  const storageDir = extensionContext && extensionContext.globalStorageUri
    ? extensionContext.globalStorageUri.fsPath
    : null;
  if (storageDir) {
    const cached = downloader.cachedBinaryPath(storageDir);
    if (!forceDownload && downloader.isExecutableFile(cached)) {
      outputChannel.appendLine(`[anima-lsp] using cached anima binary: ${cached}`);
      return cached;
    }

    const autoDownload = getAppSetting('autoDownload', true);
    const channel = getAppSetting('releaseChannel', 'auto');
    if (forceDownload || autoDownload) {
      const result = await vscode.window.withProgress(
        {
          location: vscode.ProgressLocation.Notification,
          title: 'Downloading Anima language server from GitHub Releases...',
          cancellable: false,
        },
        () =>
          downloader.downloadLatestBinary({
            storageDir,
            channel,
            log: (msg) => outputChannel.appendLine(msg),
            beforeInstall,
          })
      );
      outputChannel.appendLine(`[anima-lsp] installed ${result.tag} at ${result.binaryPath}`);
      return result.binaryPath;
    }
  }

  return configured || 'anima';
}

async function startClient(forceDownload = false) {
  let stoppedForInstall = false;
  try {
    const serverPath = await resolveServerPath(forceDownload, () => {
      // Stop the old process only after download + SHA-256 verification + extraction
      // succeed, so a failed update never disables the running server while still
      // releasing the executable lock on Windows before overwrite.
      if (client) {
        client.stop();
        client = null;
        stoppedForInstall = true;
      }
    });
    if (client && !stoppedForInstall) {
      client.stop();
      client = null;
    }
    const nextClient = new AnimaLSPClient(serverPath, outputChannel);
    client = nextClient;
    await nextClient.start();
    return true;
  } catch (err) {
    outputChannel.appendLine(`[anima-lsp] start failed: ${err.message}`);
    vscode.window.showErrorMessage(
      `Anima Language Server failed to start: ${err.message}`
    );
    return false;
  }
}

function activate(context) {
  extensionContext = context;
  outputChannel = vscode.window.createOutputChannel('Anima LSP');
  diagCollection = vscode.languages.createDiagnosticCollection('anima');
  context.subscriptions.push(outputChannel, diagCollection);

  startClient(false);

  context.subscriptions.push(
    vscode.commands.registerCommand('anima.restartServer', async () => {
      if (await startClient(false)) {
        vscode.window.showInformationMessage('Anima Language Server restarted.');
      }
    }),
    vscode.commands.registerCommand('anima.updateServer', async () => {
      const configured = getAppSetting('serverPath', 'anima');
      if (isCustomServerPath(configured)) {
        vscode.window.showInformationMessage(
          `Custom "anima.serverPath" (${configured}) is active. Clear it in Settings to use the managed GitHub Release binary.`
        );
        return;
      }
      if (await startClient(true)) {
        vscode.window.showInformationMessage('Anima binary updated and Language Server restarted.');
      }
    })
  );

  context.subscriptions.push(
    vscode.workspace.onDidOpenTextDocument((doc) => {
      if (doc.languageId === 'anima' && client && client.ready) client.didOpen(doc);
    }),
    vscode.workspace.onDidChangeTextDocument((ev) => {
      if (ev.document.languageId !== 'anima' || !client || !client.ready) return;
      const key = ev.document.uri.toString();
      if (changeTimers.has(key)) clearTimeout(changeTimers.get(key).timer);
      const docRef = ev.document;
      const timer = setTimeout(() => {
        changeTimers.delete(key);
        if (client && client.ready) client.didChange(docRef);
      }, 180);
      changeTimers.set(key, { timer, doc: docRef });
    }),
    vscode.workspace.onDidSaveTextDocument((doc) => {
      clearPendingChange(doc.uri.toString());
      if (doc.languageId === 'anima' && client && client.ready) client.didSave(doc);
    }),
    vscode.workspace.onDidCloseTextDocument((doc) => {
      clearPendingChange(doc.uri.toString());
      if (doc.languageId === 'anima' && client && client.ready) client.didClose(doc);
    })
  );

  context.subscriptions.push(
    vscode.languages.registerHoverProvider('anima', {
      async provideHover(doc, pos) {
        if (!client || !client.ready) return null;
        flushPendingChange(doc);
        const res = await client.request('textDocument/hover', {
          textDocument: { uri: doc.uri.toString() },
          position: { line: pos.line, character: pos.character },
        });
        if (!res || !res.contents) return null;
        const md = new vscode.MarkdownString(res.contents.value || '');
        return new vscode.Hover(md);
      },
    }),
    vscode.languages.registerDefinitionProvider('anima', {
      async provideDefinition(doc, pos) {
        if (!client || !client.ready) return null;
        flushPendingChange(doc);
        const res = await client.request('textDocument/definition', {
          textDocument: { uri: doc.uri.toString() },
          position: { line: pos.line, character: pos.character },
        });
        if (!res || !res.uri) return null;
        return new vscode.Location(
          vscode.Uri.parse(res.uri),
          new vscode.Range(
            new vscode.Position(res.range.start.line, res.range.start.character),
            new vscode.Position(res.range.end.line, res.range.end.character)
          )
        );
      },
    }),
    vscode.languages.registerDocumentSymbolProvider('anima', {
      async provideDocumentSymbols(doc) {
        if (!client || !client.ready) return [];
        flushPendingChange(doc);
        const res = await client.request('textDocument/documentSymbol', {
          textDocument: { uri: doc.uri.toString() },
        });
        return Array.isArray(res) ? res.map(convertSymbol) : [];
      },
    }),
    vscode.languages.registerCompletionItemProvider(
      'anima',
      {
        async provideCompletionItems(doc, pos) {
          if (!client || !client.ready) return [];
          flushPendingChange(doc);
          const res = await client.request('textDocument/completion', {
            textDocument: { uri: doc.uri.toString() },
            position: { line: pos.line, character: pos.character },
          });
          const items = (res && res.items) || [];
          return items.map((it) => {
            const ci = new vscode.CompletionItem(it.label, toVSCodeCompletionKind(it.kind));
            if (it.detail) ci.detail = it.detail;
            if (it.documentation) ci.documentation = new vscode.MarkdownString(it.documentation);
            if (it.sortText) ci.sortText = it.sortText;
            if (it.insertText) {
              ci.insertText =
                it.insertTextFormat === 2
                  ? new vscode.SnippetString(it.insertText)
                  : it.insertText;
            }
            return ci;
          });
        },
      },
      '.'
    ),
    vscode.languages.registerSignatureHelpProvider(
      'anima',
      {
        async provideSignatureHelp(doc, pos) {
          if (!client || !client.ready) return null;
          flushPendingChange(doc);
          const res = await client.request('textDocument/signatureHelp', {
            textDocument: { uri: doc.uri.toString() },
            position: { line: pos.line, character: pos.character },
          });
          if (!res || !Array.isArray(res.signatures) || res.signatures.length === 0) return null;
          const help = new vscode.SignatureHelp();
          help.activeSignature = res.activeSignature || 0;
          help.activeParameter = res.activeParameter || 0;
          help.signatures = res.signatures.map((s) => {
            const si = new vscode.SignatureInformation(
              s.label,
              s.documentation ? new vscode.MarkdownString(s.documentation) : undefined
            );
            si.parameters = (s.parameters || []).map((p) => new vscode.ParameterInformation(p.label));
            return si;
          });
          return help;
        },
      },
      '(',
      ','
    ),
    vscode.languages.registerDocumentFormattingEditProvider('anima', {
      async provideDocumentFormattingEdits(doc, options) {
        if (!client || !client.ready) return [];
        flushPendingChange(doc);
        const res = await client.request('textDocument/formatting', {
          textDocument: { uri: doc.uri.toString() },
          options: { tabSize: options.tabSize, insertSpaces: options.insertSpaces },
        });
        if (!Array.isArray(res)) return [];
        return res.map((ed) => new vscode.TextEdit(toVSCodeRange(ed.range), ed.newText));
      },
    }),
    vscode.languages.registerCodeActionsProvider(
      'anima',
      {
        async provideCodeActions(doc, range, ctx) {
          if (!client || !client.ready) return [];
          flushPendingChange(doc);
          const res = await client.request('textDocument/codeAction', {
            textDocument: { uri: doc.uri.toString() },
            range: fromVSCodeRange(range),
            context: {
              diagnostics: (ctx.diagnostics || []).map((d) => ({
                range: fromVSCodeRange(d.range),
                severity: d.severity + 1,
                code: typeof d.code === 'string' ? d.code : '',
                source: d.source || '',
                message: d.message,
              })),
            },
          });
          if (!Array.isArray(res)) return [];
          return res.map((a) => {
            const ca = new vscode.CodeAction(a.title, vscode.CodeActionKind.QuickFix);
            ca.isPreferred = Boolean(a.isPreferred);
            if (a.edit && a.edit.changes) {
              ca.edit = toVSCodeWorkspaceEdit(a.edit);
            }
            return ca;
          });
        },
      },
      { providedCodeActionKinds: [vscode.CodeActionKind.QuickFix] }
    ),
    vscode.languages.registerReferenceProvider('anima', {
      async provideReferences(doc, pos, ctx) {
        if (!client || !client.ready) return [];
        flushPendingChange(doc);
        const res = await client.request('textDocument/references', {
          textDocument: { uri: doc.uri.toString() },
          position: { line: pos.line, character: pos.character },
          context: { includeDeclaration: Boolean(ctx.includeDeclaration) },
        });
        if (!Array.isArray(res)) return [];
        return res.map((loc) => new vscode.Location(vscode.Uri.parse(loc.uri), toVSCodeRange(loc.range)));
      },
    }),
    vscode.languages.registerRenameProvider('anima', {
      async prepareRename(doc, pos) {
        if (!client || !client.ready) return null;
        flushPendingChange(doc);
        const res = await client.request('textDocument/prepareRename', {
          textDocument: { uri: doc.uri.toString() },
          position: { line: pos.line, character: pos.character },
        });
        if (!res || !res.range) return null;
        return { range: toVSCodeRange(res.range), placeholder: res.placeholder || '' };
      },
      async provideRenameEdits(doc, pos, newName) {
        if (!client || !client.ready) return null;
        flushPendingChange(doc);
        const res = await client.request('textDocument/rename', {
          textDocument: { uri: doc.uri.toString() },
          position: { line: pos.line, character: pos.character },
          newName,
        });
        if (!res || !res.changes) return null;
        return toVSCodeWorkspaceEdit(res);
      },
    }),
    vscode.languages.registerDocumentHighlightProvider('anima', {
      async provideDocumentHighlights(doc, pos) {
        if (!client || !client.ready) return [];
        flushPendingChange(doc);
        const res = await client.request('textDocument/documentHighlight', {
          textDocument: { uri: doc.uri.toString() },
          position: { line: pos.line, character: pos.character },
        });
        if (!Array.isArray(res)) return [];
        return res.map((h) => new vscode.DocumentHighlight(toVSCodeRange(h.range)));
      },
    }),
    vscode.languages.registerInlayHintsProvider('anima', {
      async provideInlayHints(doc, range) {
        if (!client || !client.ready) return [];
        flushPendingChange(doc);
        const res = await client.request('textDocument/inlayHint', {
          textDocument: { uri: doc.uri.toString() },
          range: fromVSCodeRange(range),
        });
        if (!Array.isArray(res)) return [];
        return res.map((h) => {
          const ih = new vscode.InlayHint(
            new vscode.Position(h.position.line, h.position.character),
            h.label,
            h.kind === 2 ? vscode.InlayHintKind.Parameter : vscode.InlayHintKind.Type
          );
          ih.paddingLeft = Boolean(h.paddingLeft);
          return ih;
        });
      },
    }),
    vscode.languages.registerFoldingRangeProvider('anima', {
      async provideFoldingRanges(doc) {
        if (!client || !client.ready) return [];
        flushPendingChange(doc);
        const res = await client.request('textDocument/foldingRange', {
          textDocument: { uri: doc.uri.toString() },
        });
        if (!Array.isArray(res)) return [];
        return res.map((r) => {
          const kind =
            r.kind === 'comment'
              ? vscode.FoldingRangeKind.Comment
              : vscode.FoldingRangeKind.Region;
          return new vscode.FoldingRange(r.startLine, r.endLine, kind);
        });
      },
    }),
    vscode.languages.registerWorkspaceSymbolProvider({
      async provideWorkspaceSymbols(query) {
        if (!client || !client.ready) return [];
        const res = await client.request('workspace/symbol', { query: query || '' });
        if (!Array.isArray(res)) return [];
        return res.map(
          (s) =>
            new vscode.SymbolInformation(
              s.name,
              toVSCodeSymbolKind(s.kind),
              '',
              new vscode.Location(vscode.Uri.parse(s.location.uri), toVSCodeRange(s.location.range))
            )
        );
      },
    })
  );
}

const changeTimers = new Map();

function clearPendingChange(key) {
  if (changeTimers.has(key)) {
    clearTimeout(changeTimers.get(key).timer);
    changeTimers.delete(key);
  }
}

function flushPendingChange(doc) {
  if (!doc || !client || !client.ready) return;
  const key = doc.uri.toString();
  if (changeTimers.has(key)) {
    clearTimeout(changeTimers.get(key).timer);
    changeTimers.delete(key);
    client.didChange(doc);
  }
}

function toVSCodeRange(r) {
  return new vscode.Range(
    new vscode.Position(r.start.line, r.start.character),
    new vscode.Position(r.end.line, r.end.character)
  );
}

function fromVSCodeRange(r) {
  return {
    start: { line: r.start.line, character: r.start.character },
    end: { line: r.end.line, character: r.end.character },
  };
}

function toVSCodeWorkspaceEdit(edit) {
  const we = new vscode.WorkspaceEdit();
  for (const [uriStr, edits] of Object.entries(edit.changes || {})) {
    const uri = vscode.Uri.parse(uriStr);
    for (const ed of edits) {
      we.replace(uri, toVSCodeRange(ed.range), ed.newText);
    }
  }
  return we;
}

function deactivate() {
  for (const entry of changeTimers.values()) clearTimeout(entry.timer);
  changeTimers.clear();
  if (client) {
    client.stop();
    client = null;
  }
}

module.exports = { activate, deactivate };
