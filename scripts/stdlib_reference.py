"""Build static module pages and one shared navigation tree in each language."""
from html import escape
import json
from pathlib import Path
import re
import subprocess


GROUPS = [
    ("core", "Language", "语言基础", "prelude fp"),
    ("text", "Text and bytes", "文本与字节", "strings utf8 bytes regex"),
    ("collections", "Collections", "集合", "sort set deque"),
    ("data", "Data and encoding", "数据与编码", "decimal csv json toml compress crypto"),
    ("cli-time", "System and time", "系统与时间", "cli argparse io log fs path time datetime"),
    ("tasks", "Concurrency and networking", "并发与网络", "context concurrent requests socket"),
]
ALIASES = {"argparse": "ap", "concurrent": "conc", "socket": "sock", "requests": "req",
           "set": "sets", "deque": "dq", "context": "ctx", "regex": "rx", "datetime": "dt",
           "decimal": "dec", "compress": "codec", "strings": "s", "utf8": "u"}
KINDS = {
    "type": ("Type", "类型"), "entity": ("Entity", "实体"), "constant": ("Constant", "常量"),
    "constructor": ("Constructor", "构造器"), "def": ("Function", "函数"),
    "procedure": ("Procedure", "过程"), "method": ("Method", "方法"),
}


def descriptions(api):
    modules = {}
    entries = {}
    for row in Path("scripts/stdlibapi/descriptions.txt").read_text(encoding="utf-8").splitlines():
        if not row or row.startswith("#"):
            continue
        names, en, zh = row.split("|")
        if not en or not zh:
            raise ValueError(f"missing translation: {names}")
        if names.startswith("@"):
            module = names[1:]
            if module in modules:
                raise ValueError(f"duplicate module: {module}")
            modules[module] = (en, zh)
            entries[module] = {}
        else:
            for name in names.split():
                if name in entries[module]:
                    raise ValueError(f"duplicate entry: {module}.{name}")
                entries[module][name] = (en, zh)
    ordered = [m for *_, group in GROUPS for m in group.split()]
    if sorted(ordered) != sorted(api) or modules.keys() != api.keys():
        raise ValueError(f"check module groups and descriptions: {ordered}, {modules.keys()}, {api.keys()}")
    for module, members in api.items():
        if diff := members.keys() ^ entries[module].keys():
            raise ValueError(f"check {module} descriptions: {sorted(diff)}")
    return modules, entries


def url(module):
    return f"./stdlib-{module}.html" if module else "./stdlib.html"


class Reference:
    def __init__(self, api, modules, entries, zh):
        self.api = api
        self.modules = modules
        self.entries = entries
        self.zh = zh

    def label(self, en, zh):
        return zh if self.zh else en

    def title(self, module):
        if module == "prelude":
            return self.label("Prelude", "内置接口")
        return "std." + module

    def sidebar(self, current):
        title = self.label("Standard library", "标准库")
        search = self.label("Find module or member (/)", "搜索模块或成员（/）")
        empty = self.label("No matches", "无匹配结果")
        parts = [f'''<aside class="sidebar api-sidebar">
      <details open>
        <summary>{title} · {self.label("Contents", "目录")}</summary>
        <input class="search-box" type="search" aria-label="{search}" placeholder="{search}" data-api-search>
        <nav aria-label="{title}">
          <a href="./stdlib.html">{self.label("Module index", "模块索引")}</a>
          <p hidden role="status">{empty}</p>''']
        for _, en, zh, group in GROUPS:
            parts.append(f'<div class="api-group"><strong>{self.label(en, zh)}</strong>')
            for module in group.split():
                active = ' aria-current="page"' if module == current else ""
                href = url(module)
                summary = escape(self.modules[module][self.zh])
                parts.append(f'<div class="api-module"><a href="{href}" title="{summary}"{active}>{self.title(module)}</a>')
                for name in self.api[module]:
                    sig = self.signature(module, name)
                    terms = escape(f"{sig} {self.entries[module][name][self.zh]}")
                    parts.append(f'<a href="{href}#{name}" data-terms="{terms}">{name}</a>')
                parts.append("</div>")
            parts.append("</div>")
        return "\n".join(parts) + "\n</nav></details></aside>"

    def index(self):
        parts = []
        for anchor, en, zh, group in GROUPS:
            parts.append(f'<section class="section-block" id="{anchor}"><h2>{self.label(en, zh)}</h2>')
            for module in group.split():
                summary = escape(self.modules[module][self.zh])
                parts.append(f'<a class="api-row" id="{module}" href="{url(module)}">'
                             f'<b>{self.title(module)}</b><span>{summary}</span>'
                             f'<span>{len(self.api[module])} {self.label("entries", "项")} →</span></a>')
            parts.append("</section>")
        return "\n".join(parts)

    def signature(self, module, name):
        item = self.api[module][name]
        sig = item["signature"]
        kind = item["kind"]
        if (kind == "def" and module != "prelude") or (
                kind == "constructor" and module in ("concurrent", "requests")):
            alias = ALIASES.get(module, module)
            sig = "\n".join(f"{alias}.{line}" for line in sig.splitlines())
        fields = item.get("fields", [])
        if fields:
            sig += ":\n    " + "\n    ".join(fields)
        return sig

    def member(self, module, name):
        sig = self.signature(module, name)
        kind = self.api[module][name]["kind"]
        if kind == "def" and sig.endswith(" -> void"):
            kind = "procedure"
        return f'''<article class="api-entry" id="{name}">
          <h3><a href="#{name}">{name}</a> <small>{KINDS[kind][self.zh]}</small></h3>
          <code class="api-signature">{escape(sig)}</code>
          <p>{escape(self.entries[module][name][self.zh])}</p>
        </article>'''

    def content(self, module, example):
        title = self.title(module)
        parts = [f'<a href="./stdlib.html">{self.label("Standard library", "标准库")}</a> / {title}',
                 f'<h1>{title}</h1><p>{escape(self.modules[module][self.zh])}</p>']
        if module != "prelude":
            parts.append(f'<code>import std.{module} as {ALIASES.get(module, module)}</code>')
        parts.append(f' <a href="#example">{self.label("Example", "查看示例")} ↓</a>')
        parts.append(self.label(
            '<p class="api-key">? marks an optional argument. T, U, K, V and E stand for types. '
            'Call methods on an instance. A void return means no value. '
            'Pass timeout_ms by name as the last argument.</p>',
            '<p class="api-key">参数名后的 ? 表示可省略。T、U、K、V、E 代表类型。方法在实例上调用，void 表示无返回值。'
            '如需 timeout_ms，请放在最后并写明参数名。</p>'))
        if module == "fp":
            parts.append(self.label('<p><code>fp.take(xs, 2)</code> is equivalent to <code>xs |&gt; take(2)</code>.</p>',
                                    '<p><code>fp.take(xs, 2)</code> 等价于 <code>xs |&gt; take(2)</code>。</p>'))
        groups = [
            (("type", "entity", "constant"), "Types and constants", "类型与常量"),
            (("constructor",), "Constructors", "构造器"),
            (("def",), "Functions and procedures", "函数与过程"),
            (("method",), "Methods", "方法"),
        ]
        remaining = set(self.api[module])
        for kinds, en, zh in groups:
            names = [n for n, item in self.api[module].items() if item["kind"] in kinds]
            if names:
                parts.append(f'<section class="section-block"><h2>{self.label(en, zh)}</h2>')
                parts.extend(self.member(module, name) for name in names)
                remaining.difference_update(names)
                parts.append("</section>")
        if remaining:
            raise ValueError(f"unhandled declarations in {module}: {sorted(remaining)}")
        parts.append(f'<section class="section-block" id="example"><h2>{self.label("Example", "示例")}</h2>')
        if module in ("requests", "socket", "fs"):
            parts.append(self.label("<p>Check only in the Playground. Run locally for network or file access.</p>",
                                    "<p>此示例在 Playground 中默认只验证。请在本地运行以访问网络或文件。</p>"))
        parts.append(example)
        if Path(f"docs/stdlib/{module}.md").exists():
            parts.append(f'<p><a href="./playground.html#example=doc-{module}">{self.label("Try another example", "试用另一示例")}</a>'
                         f' · <a href="https://github.com/xiongnemo/anima/blob/main/docs/stdlib/{module}.md">'
                         f'{self.label("Format and limits", "格式与限制（英文）")}</a></p>')
        parts.append("</section>")
        return "\n".join(parts)

    def write(self, root):
        template = (root / "stdlib.html").read_text(encoding="utf-8")
        head, rest = template.split('<main class="docs-content">')
        body, foot = rest.split("</main>")
        examples = {}

        def extract(match):
            for module in match[1].split():
                if module in examples:
                    raise ValueError(f"duplicate example: {module}")
                examples[module] = match[2]
            return ""

        index = re.sub(r'<section data-modules="([^"]+)">(.*?)</section>', extract, body, flags=re.S)
        if examples.keys() != self.api.keys():
            raise ValueError(f"check module examples: {examples.keys() ^ self.api.keys()}")
        language = root / "reference.html"
        rows = []
        for _, en, zh, group in GROUPS:
            links = [f'<a href="{url(m)}">{self.title(m)}</a>' for m in group.split()]
            rows.append(f'<tr><td>{self.label(en, zh)}</td><td>{", ".join(links)}</td></tr>')
        language.write_text(language.read_text(encoding="utf-8").replace(
            "<!-- API groups -->", "\n".join(rows)), encoding="utf-8")
        for module in ["", *self.api]:
            header = head.replace("<!-- API sidebar -->", self.sidebar(module))
            if module:
                header = header.replace("<title>", f"<title>{self.title(module)} · ")
                header = header.replace('stdlib.html" data-lang-switch', f'stdlib-{module}.html" data-lang-switch')
                main = self.content(module, examples[module])
            else:
                main = index.replace("<!-- API index -->", self.index())
            page = header + '<main class="docs-content api-content">' + main + "</main>" + foot
            (root / url(module)).write_text(page, encoding="utf-8")


def write_reference(out):
    api = json.loads(subprocess.check_output(["go", "run", "./scripts/stdlibapi"]))
    modules, entries = descriptions(api)
    for zh, root in [(False, out), (True, out / "zh")]:
        Reference(api, modules, entries, zh).write(root)
