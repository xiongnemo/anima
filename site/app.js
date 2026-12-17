(() => {
  // 1. Shared navigation, theme toggle & language helpers
  const root = document.documentElement;
  const isZh = (root.getAttribute('lang') || '').toLowerCase().startsWith('zh');
  const menu = document.querySelector('.nav-toggle');
  if (menu) {
    const nav = document.getElementById(menu.getAttribute('aria-controls'));
    const isOpen = () => menu.getAttribute('aria-expanded') === 'true';
    const close = () => menu.setAttribute('aria-expanded', 'false');
    close();
    menu.addEventListener('click', () => {
      menu.setAttribute('aria-expanded', String(!isOpen()));
    });
    document.addEventListener('click', (event) => {
      if (isOpen() && !menu.contains(event.target)) close();
    });
    document.addEventListener('focusin', (event) => {
      if (isOpen() && !menu.contains(event.target) && !nav.contains(event.target)) close();
    });
    document.addEventListener('keydown', (event) => {
      if (event.key === 'Escape' && isOpen()) {
        close();
        menu.focus();
      }
    });
    window.addEventListener('resize', () => {
      if (isOpen() && !menu.offsetWidth) close();
    });
    window.addEventListener('pagehide', close);
  }

  let saved = null;
  try {
    saved = localStorage.getItem('anima-theme');
  } catch {
    saved = null;
  }
  if (saved === 'light' || saved === 'dark') {
    root.setAttribute('data-theme', saved);
  }
  const themeBtn = document.querySelector('[data-theme-toggle]');
  function updateThemeLabel() {
    if (!themeBtn) return;
    const isLight = root.getAttribute('data-theme') === 'light';
    themeBtn.textContent = isZh ? (isLight ? '深色' : '浅色') : (isLight ? 'Dark' : 'Light');
  }
  updateThemeLabel();
  if (themeBtn) {
    themeBtn.addEventListener('click', () => {
      const next = root.getAttribute('data-theme') === 'light' ? 'dark' : 'light';
      root.setAttribute('data-theme', next);
      try {
        localStorage.setItem('anima-theme', next);
      } catch {
        // Ignore storage errors when browser storage is blocked.
      }
      updateThemeLabel();
    });
  }

  // Language switcher: preserve hash anchor and remember preference
  document.querySelectorAll('[data-lang-switch]').forEach((link) => {
    link.addEventListener('click', (e) => {
      const lang = link.getAttribute('data-lang-switch');
      try {
        if (lang) localStorage.setItem('anima-lang', lang);
      } catch {
        // Ignore storage errors when browser storage is blocked.
      }
      const href = link.getAttribute('href');
      if (href && window.location.hash && !href.includes('#')) {
        e.preventDefault();
        window.location.href = href + window.location.hash;
      }
    });
  });

  // 2. Tab groups
  document.querySelectorAll('[data-tabs]').forEach((group) => {
    const buttons = group.querySelectorAll('[data-tab-btn]');
    const panels = group.querySelectorAll('[data-tab-panel]');
    buttons.forEach((btn) => {
      btn.addEventListener('click', () => {
        const target = btn.getAttribute('data-tab-btn');
        buttons.forEach((b) => b.classList.toggle('active', b === btn));
        panels.forEach((p) =>
          p.classList.toggle('active', p.getAttribute('data-tab-panel') === target)
        );
      });
    });
  });

  // 3. Lightweight Anima syntax highlighter (zero external deps)
  const KEYWORDS = new Set([
    'import', 'as', 'def', 'mut', 'own', 'if', 'elif', 'else', 'match', 'for', 'in',
    'while', 'return', 'run_workflow', 'and', 'or', 'not', 'implies', 'True', 'False',
    'None', 'with', 'type', 'entity', 'rel', 'invariant', 'requires', 'ensures',
    'decreases', 'old', 'port', 'extern', 'protocol', 'machine', 'monitor', 'property',
    'progress', 'system', 'compose', 'check', 'hide', 'priority_low', 'deadlock_free',
    'satisfies', 'ltl', 'always', 'eventually', 'workflow', 'verify', 'pool', 'start',
    'step', 'choice', 'merge', 'fork', 'branch', 'join', 'after', 'when', 'sync',
    'acquire', 'release', 'call', 'done', 'model', 'scope', 'fact', 'assert', 'run',
    'forall', 'all', 'exists', 'some', 'no', 'one', 'lone', 'role', 'state', 'message',
    'network', 'max_inflight', 'max_crashes', 'bound', 'max_states', 'action', 'on',
    'recv', 'send', 'broadcast', 'reachable', 'var',
    'macro', 'each', 'derive', 'emit', 'quote'
  ]);
  const TYPES = new Set([
    'int', 'bool', 'str', 'unit', 'void', 'list', 'map', 'Option', 'Result', 'ByteView',
    'Some', 'Ok', 'Err'
  ]);

  function escapeHtml(s) {
    return s.replace(/&/g, '&amp;').replace(/</g, '&lt;').replace(/>/g, '&gt;');
  }

  function highlightDocBody(text) {
    // Highlight inline `code` spans inside ## / ##! doc comments.
    let out = '';
    let i = 0;
    while (i < text.length) {
      const tick = text.indexOf('`', i);
      if (tick === -1) {
        out += escapeHtml(text.slice(i));
        break;
      }
      const close = text.indexOf('`', tick + 1);
      if (close === -1) {
        out += escapeHtml(text.slice(i));
        break;
      }
      out += escapeHtml(text.slice(i, tick));
      out += `<span class="tok-doc-code">${escapeHtml(text.slice(tick, close + 1))}</span>`;
      i = close + 1;
    }
    return out;
  }

  function highlightPlainStringBody(body) {
    let out = '';
    let i = 0;
    while (i < body.length) {
      if (body[i] === '\\') {
        if (i + 1 < body.length) {
          out += `<span class="tok-esc">${escapeHtml(body.slice(i, i + 2))}</span>`;
          i += 2;
        } else {
          out += escapeHtml('\\');
          i += 1;
        }
        continue;
      }
      let next = body.indexOf('\\', i);
      if (next === -1) next = body.length;
      out += escapeHtml(body.slice(i, next));
      i = next;
    }
    return out;
  }

  function highlightFStringBody(body) {
    let out = '';
    let i = 0;
    let buf = '';
    const flushStr = () => {
      if (buf) {
        out += `<span class="tok-str">${buf}</span>`;
        buf = '';
      }
    };
    while (i < body.length) {
      const ch = body[i];
      if (ch === '\\' && i + 1 < body.length) {
        buf += `<span class="tok-esc">${escapeHtml(body.slice(i, i + 2))}</span>`;
        i += 2;
        continue;
      }
      if ((ch === '{' && body[i + 1] === '{') || (ch === '}' && body[i + 1] === '}')) {
        buf += `<span class="tok-esc">${escapeHtml(body.slice(i, i + 2))}</span>`;
        i += 2;
        continue;
      }
      if (ch === '{') {
        flushStr();
        const exprStart = i + 1;
        let depth = 1;
        let j = exprStart;
        while (j < body.length && depth > 0) {
          const c = body[j];
          if (c === '"' || c === "'") {
            const q = c;
            const triple = body[j + 1] === q && body[j + 2] === q;
            j += triple ? 3 : 1;
            while (j < body.length) {
              if (body[j] === '\\' && j + 1 < body.length) {
                j += 2;
                continue;
              }
              if (triple) {
                if (body[j] === q && body[j + 1] === q && body[j + 2] === q) {
                  j += 3;
                  break;
                }
              } else if (body[j] === q) {
                j++;
                break;
              }
              j++;
            }
            continue;
          }
          if (c === '{') depth++;
          else if (c === '}') depth--;
          if (depth > 0) j++;
        }
        if (depth === 0) {
          const exprSrc = body.slice(exprStart, j);
          out += `<span class="tok-interp-brace">{</span><span class="tok-interp">${highlightAnima(exprSrc)}</span><span class="tok-interp-brace">}</span>`;
          i = j + 1;
        } else {
          // Unclosed brace: render remainder as string text.
          buf += escapeHtml(body.slice(i));
          break;
        }
        continue;
      }
      buf += escapeHtml(ch);
      i++;
    }
    flushStr();
    return out;
  }

  function highlightAnima(src) {
    let out = '';
    let i = 0;
    const n = src.length;
    while (i < n) {
      const ch = src[i];

      // Comments: ##! (module doc), ## (declaration doc), # / ### (ordinary comment)
      if (ch === '#') {
        let end = src.indexOf('\n', i);
        if (end === -1) end = n;
        const line = src.slice(i, end);
        if (line.startsWith('##!')) {
          out += `<span class="tok-doc-mod"><span class="tok-doc-punct">##!</span>${highlightDocBody(line.slice(3))}</span>`;
        } else if (line.startsWith('##') && line[2] !== '#') {
          out += `<span class="tok-doc"><span class="tok-doc-punct">##</span>${highlightDocBody(line.slice(2))}</span>`;
        } else {
          out += `<span class="tok-cmt">${escapeHtml(line)}</span>`;
        }
        i = end;
        continue;
      }

      // Strings & f-strings (single-line and triple-quoted multiline)
      const isFStr = ch === 'f' && (src[i + 1] === '"' || src[i + 1] === "'");
      if (ch === '"' || ch === "'" || isFStr) {
        let j = isFStr ? i + 1 : i;
        const quote = src[j];
        const isTriple = src[j + 1] === quote && src[j + 2] === quote;
        const delim = isTriple ? quote + quote + quote : quote;
        const bodyStart = j + delim.length;
        j = bodyStart;
        let closed = false;
        while (j < n) {
          if (src[j] === '\\' && j + 1 < n) {
            j += 2;
            continue;
          }
          if (isTriple) {
            if (src[j] === quote && src[j + 1] === quote && src[j + 2] === quote) {
              // Consume extra quotes before closing delimiter (e.g. """a"""" -> a").
              while (j + 3 < n && src[j + 3] === quote) j++;
              closed = true;
              break;
            }
          } else {
            if (src[j] === quote) {
              closed = true;
              break;
            }
            if (src[j] === '\n') break;
          }
          j++;
        }
        const body = src.slice(bodyStart, j);
        const closeDelim = closed ? delim : '';
        i = closed ? j + delim.length : j;

        if (isFStr) {
          out += `<span class="tok-fprefix">f</span><span class="tok-str">${escapeHtml(delim)}</span>`;
          out += highlightFStringBody(body);
          if (closeDelim) out += `<span class="tok-str">${escapeHtml(closeDelim)}</span>`;
        } else {
          out += `<span class="tok-str">${escapeHtml(delim)}${highlightPlainStringBody(body)}${escapeHtml(closeDelim)}</span>`;
        }
        continue;
      }

      // Numbers
      if (/[0-9]/.test(ch)) {
        const m = src.slice(i).match(/^(0x[0-9a-fA-F_]+|0b[01_]+|0o[0-7_]+|[0-9][0-9_]*(\.[0-9_]+)?)/);
        if (m) {
          out += `<span class="tok-num">${escapeHtml(m[0])}</span>`;
          i += m[0].length;
          continue;
        }
      }

      // Identifiers, keywords, types, function names
      if (/[A-Za-z_]/.test(ch)) {
        const m = src.slice(i).match(/^[A-Za-z_][A-Za-z0-9_]*/);
        const word = m[0];
        const nextCh = src[i + word.length];
        if (KEYWORDS.has(word)) {
          out += `<span class="tok-kw">${escapeHtml(word)}</span>`;
        } else if (TYPES.has(word)) {
          out += `<span class="tok-type">${escapeHtml(word)}</span>`;
        } else if (nextCh === '(' || (nextCh === '!' && src[i + word.length + 1] !== '=')) {
          out += `<span class="tok-fn">${escapeHtml(word)}</span>`;
        } else {
          out += escapeHtml(word);
        }
        i += word.length;
        continue;
      }

      out += escapeHtml(ch);
      i++;
    }
    return out;
  }

  document.querySelectorAll('pre > code.language-anima, pre > code[data-lang="anima"]').forEach((el) => {
    const raw = el.textContent;
    el.dataset.rawCode = raw;
    el.innerHTML = highlightAnima(raw);
  });

  // Capture section text before injecting copy buttons so button labels do not pollute search.
  // Expose highlighter and UTF-8 base64url helpers for the Playground
  window.AnimaHighlight = highlightAnima;
  window.AnimaEncodeCode = function encodeAnimaCode(str) {
    const bytes = new TextEncoder().encode(str);
    let bin = '';
    bytes.forEach((b) => { bin += String.fromCharCode(b); });
    return btoa(bin).replace(/\+/g, '-').replace(/\//g, '_').replace(/=+$/, '');
  };
  window.AnimaDecodeCode = function decodeAnimaCode(b64) {
    const padded = b64.replace(/-/g, '+').replace(/_/g, '/') + '==='.slice((b64.length + 3) % 4);
    const bin = atob(padded);
    const bytes = new Uint8Array(bin.length);
    for (let i = 0; i < bin.length; i++) bytes[i] = bin.charCodeAt(i);
    return new TextDecoder().decode(bytes);
  };

  const sections = Array.from(document.querySelectorAll('.docs-content .section-block'));
  const sectionSearchText = new Map(
    sections.map((sec) => [sec, sec.textContent.toLowerCase()])
  );

  // 4. Copy & Try-in-Playground buttons on code blocks
  const copyLabels = isZh
    ? { copy: '复制', copied: '已复制', failed: '失败', tryPg: '在线运行 ↗' }
    : { copy: 'Copy', copied: 'Copied', failed: 'Failed', tryPg: 'Try ↗' };
  document.querySelectorAll('pre').forEach((pre) => {
    if (pre.hasAttribute('data-no-code-actions')) return;
    if (pre.parentElement && pre.parentElement.classList.contains('code-wrap')) return;
    const wrap = document.createElement('div');
    wrap.className = 'code-wrap';
    pre.parentNode.insertBefore(wrap, pre);
    wrap.appendChild(pre);

    const actions = document.createElement('div');
    actions.className = 'code-actions';

    const codeEl = pre.querySelector('code');
    const isAnimaCode = codeEl && (codeEl.classList.contains('language-anima') || codeEl.getAttribute('data-lang') === 'anima');
    if ((isAnimaCode || pre.dataset.pgExample) && !document.getElementById('pg-editor')) {
      const preset = codeEl.dataset && codeEl.dataset.pgPreset;
      const raw = ((codeEl.dataset && codeEl.dataset.rawCode) || pre.textContent || '').trim();
      if (preset || raw.length > 0) {
        const tryLink = document.createElement('a');
        tryLink.className = 'try-btn';
        tryLink.textContent = copyLabels.tryPg;
        if (pre.dataset.pgExample) {
          tryLink.href = `./playground.html#example=${encodeURIComponent(pre.dataset.pgExample)}`;
        } else {
          tryLink.href = preset
            ? `./playground.html#preset=${encodeURIComponent(preset)}`
            : `./playground.html#code=${window.AnimaEncodeCode(raw + '\n')}`;
        }
        actions.appendChild(tryLink);
      }
    }

    const btn = document.createElement('button');
    btn.type = 'button';
    btn.className = 'copy-btn';
    btn.textContent = copyLabels.copy;
    btn.addEventListener('click', async () => {
      const text = (codeEl && codeEl.dataset.rawCode) || pre.textContent;
      try {
        await navigator.clipboard.writeText(text.trim());
        btn.textContent = copyLabels.copied;
        setTimeout(() => { btn.textContent = copyLabels.copy; }, 1400);
      } catch {
        btn.textContent = copyLabels.failed;
        setTimeout(() => { btn.textContent = copyLabels.copy; }, 1400);
      }
    });
    actions.appendChild(btn);
    wrap.appendChild(actions);
  });

  // Static chapter and module links remain usable without JavaScript.
  const apiSearch = document.querySelector('[data-api-search]');
  if (apiSearch) {
    const panel = apiSearch.closest('details');
    const nav = panel.querySelector('nav');
    const narrow = window.matchMedia('(max-width: 900px)');
    const resize = () => { panel.open = !narrow.matches; };
    resize();
    narrow.addEventListener('change', resize);
    const current = nav.querySelector('[aria-current="page"]');
    const groups = Array.from(nav.querySelectorAll('.api-group'));
    const modules = Array.from(nav.querySelectorAll('.api-module'), el => {
      const link = el.firstElementChild;
      const name = link.textContent;
      const path = link.getAttribute('href').replace(/^\.\/(?:stdlib|reference)-|\.html$/g, '');
      return {
        el,
        text: `${name} ${path} ${link.title}`.toLowerCase(),
        members: Array.from(el.querySelectorAll('[data-terms]'), a => ({
          a, text: `${name}.${a.textContent} ${path}.${a.textContent} ${a.dataset.terms}`.toLowerCase()
        }))
      };
    });
    const filter = () => {
      const q = apiSearch.value.trim().toLowerCase();
      nav.classList.toggle('filtering', !!q);
      for (const mod of modules) {
        const match = mod.text.includes(q);
        let found = match;
        for (const member of mod.members) {
          member.a.hidden = !match && !member.text.includes(q);
          if (!member.a.hidden) found = true;
        }
        mod.el.hidden = !found;
      }
      groups.forEach(group => { group.hidden = !group.querySelector('.api-module:not([hidden])'); });
      nav.querySelector('[role="status"]').hidden = groups.some(group => !group.hidden);
      nav.scrollTop = 0;
    };
    const locate = () => {
      const id = location.hash.slice(1);
      // Old single-page bookmarks point at the corresponding index row.
      const legacy = document.getElementById(id);
      if (legacy?.classList.contains('api-row')) {
        location.replace(legacy.href);
        return;
      }
      if (!current) return;
      let selected = current;
      current.parentElement.querySelectorAll('[data-terms]').forEach(a => {
        if (id && a.hash === location.hash) {
          a.setAttribute('aria-current', 'location');
          selected = a;
        } else {
          a.removeAttribute('aria-current');
        }
      });
      if (panel.open && !apiSearch.value) {
        nav.scrollTop += selected.getBoundingClientRect().top - nav.getBoundingClientRect().top - 48;
      }
    };
    apiSearch.addEventListener('input', filter);
    document.addEventListener('keydown', e => {
      if (e.key === '/' && !e.ctrlKey && !e.metaKey && !e.altKey &&
          !e.target.matches('input, textarea, [contenteditable]')) {
        e.preventDefault();
        panel.open = true;
        apiSearch.focus();
      } else if (e.key === 'Escape' && document.activeElement === apiSearch) {
        apiSearch.value = '';
        filter();
        apiSearch.blur();
        locate();
      }
    });
    nav.addEventListener('click', e => {
      if (narrow.matches && e.target.closest('a')) panel.open = false;
    });
    window.addEventListener('hashchange', locate);
    window.addEventListener('pageshow', () => { filter(); locate(); });
  }

  // 5. Reference search filter & TOC active highlight
  const searchInput = document.querySelector('[data-ref-search]');
  const tocLinks = Array.from(document.querySelectorAll('.toc-list a'));
  const tocMap = new Map(tocLinks.map((a) => [a.getAttribute('href').slice(1), a]));
  const emptyNotice = document.querySelector('[data-search-empty]');

  if (searchInput && sections.length > 0) {
    document.addEventListener('keydown', (e) => {
      if (e.key === '/' && document.activeElement !== searchInput && !/INPUT|TEXTAREA/.test(document.activeElement.tagName)) {
        e.preventDefault();
        searchInput.focus();
      }
    });

    searchInput.addEventListener('input', () => {
      const q = searchInput.value.trim().toLowerCase();
      let shown = 0;
      sections.forEach((sec) => {
        const items = sec.hasAttribute('data-filter-items')
          ? Array.from(sec.querySelectorAll('.card, tbody tr'))
          : [];
        let match;
        if (items.length > 0) {
          const heading = sec.querySelector('h2');
          const headingMatch = !q || (heading && heading.textContent.toLowerCase().includes(q));
          let itemShown = 0;
          items.forEach((el) => {
            const elMatch = headingMatch || el.textContent.toLowerCase().includes(q);
            el.style.display = elMatch ? '' : 'none';
            if (elMatch) itemShown++;
          });
          match = headingMatch || itemShown > 0;
        } else {
          const text = sectionSearchText.get(sec) || '';
          match = !q || text.includes(q);
        }
        sec.style.display = match ? '' : 'none';
        const link = tocMap.get(sec.id);
        if (link && link.parentElement) {
          link.parentElement.style.display = match ? '' : 'none';
        }
        if (match) shown++;
      });
      if (emptyNotice) {
        emptyNotice.style.display = shown === 0 ? 'block' : 'none';
      }
    });
  }

  if (tocLinks.length > 0 && 'IntersectionObserver' in window) {
    const obs = new IntersectionObserver(
      (entries) => {
        entries.forEach((entry) => {
          if (entry.isIntersecting) {
            tocLinks.forEach((a) => a.classList.remove('active'));
            const link = tocMap.get(entry.target.id);
            if (link) link.classList.add('active');
          }
        });
      },
      { rootMargin: '-15% 0px -70% 0px' }
    );
    sections.forEach((s) => obs.observe(s));
  }
})();
