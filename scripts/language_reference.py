"""Turn the two single-source language manuals into static, linked chapters."""
from html import escape, unescape
import re


GROUPS = [
    ("Program structure", "程序结构", "execution lexical modules"),
    ("Values and code", "值与代码", "types entities expressions statements errors functions ownership macros"),
    ("Models and verification", "模型与验证", "verification concurrency workflows relational protocols"),
    ("Appendices", "附录", "stdlib cli"),
]
ORDER = [key for _, _, group in GROUPS for key in group.split()]


def plain(text):
    return " ".join(unescape(re.sub(r"<[^>]+>", " ", text)).split())


def url(key):
    return f"./reference-{key}.html" if key else "./reference.html"


def write_language_reference(root, zh):
    def label(en, cn):
        return cn if zh else en

    template = (root / "reference.html").read_text(encoding="utf-8")
    header, body = template.split('<main class="docs-content">')
    body, footer = body.split("</main>")
    intro, *parts = re.split(r'<section id="([\w-]+)" class="section-block">', body)
    if parts[::2] != ORDER:
        raise ValueError(f"{root}: check language chapters: {parts[::2]}")

    titles, leads, topics = {}, {}, {}
    for key, chapter in zip(ORDER, parts[1::2]):
        content, end = chapter.strip().split("</section>")
        lead, *items = re.split(r'<h3 id="([\w-]+)">([^<]+)</h3>', content)
        match = re.fullmatch(r"\s*<h2>([^<]+)</h2>\s*<p>(.*?)</p>\s*", lead, re.S)
        if end or not match or not items or len(set(items[::3])) != len(items[::3]):
            raise ValueError(f"{root}: malformed language chapter {key}")
        titles[key], leads[key] = match.groups()
        topics[key] = list(zip(items[::3], items[1::3], items[2::3]))

    name = label("Language reference", "语言参考")
    search = label("Find syntax or topic (/)", "搜索语法或主题（/）")
    sidebar = [f'''<aside class="sidebar api-sidebar language-sidebar">
      <details open>
        <summary>{name} · {label("Contents", "目录")}</summary>
        <input class="search-box" type="search" aria-label="{search}" placeholder="{search}" data-api-search>
        <nav aria-label="{name}">
          <a href="{url('')}">{label("Chapter index", "章节索引")}</a>
          <p hidden role="status">{label("No matches", "无匹配结果")}</p>''']
    index = [intro]
    for en, cn, group in GROUPS:
        sidebar.append(f'<div class="api-group"><strong>{label(en, cn)}</strong>')
        index.append(f'<section class="section-block"><h2>{label(en, cn)}</h2>')
        for key in group.split():
            number = ORDER.index(key) + 1
            href = url(key)
            desc = escape(plain(leads[key]))
            sidebar.append(f'<div class="api-module"><a href="{href}" title="{desc}">{number}. {titles[key]}</a>')
            index.append(f'<div class="chapter-entry"><a class="api-row" id="{key}" href="{href}">'
                         f'<b>{number}. {titles[key]}</b><span aria-hidden="true">→</span></a>')
            links = []
            for anchor, title, text in topics[key]:
                dest = f"{href}#{anchor}"
                terms = escape(f"{anchor} {plain(text)}")
                sidebar.append(f'<a href="{dest}" data-terms="{terms}">{title}</a>')
                links.append(f'<a href="{dest}">{title}</a>')
            index.append('<div class="chapter-links">' + " · ".join(links) + "</div></div>")
            sidebar.append("</div>")
        sidebar.append("</div>")
        index.append("</section>")
    sidebar.append("</nav></details></aside>")
    tree = "\n".join(sidebar)

    for i, key in enumerate(["", *ORDER]):
        href = url(key)
        active = tree.replace(f'href="{href}"', f'href="{href}" aria-current="page"')
        head = header.replace("<!-- Language sidebar -->", active)
        if not key:
            main = "\n".join(index)
        else:
            head = head.replace("<title>", f"<title>{titles[key]} · ")
            head = head.replace('reference.html" data-lang-switch', f'reference-{key}.html" data-lang-switch')
            head = re.sub(r'<meta name="description" content="[^"]+"', lambda _:
                          f'<meta name="description" content="{escape(plain(leads[key]))}"', head)
            sections = [f'<a href="{url("")}">{name}</a> / {i} {label("of", "/")} {len(ORDER)}',
                        f'<h1>{titles[key]}</h1><p class="section-sub">{leads[key]}</p>']
            for anchor, title, text in topics[key]:
                sections.append(f'<section class="section-block" id="{anchor}">'
                                f'<h2><a href="#{anchor}">{title}</a></h2>{text}</section>')
            prev = ORDER[i - 2] if i > 1 else ""
            nxt = ORDER[i] if i < len(ORDER) else ""
            sections.append(f'<nav class="chapter-nav" aria-label="{label("Chapters", "章节")}">'
                            f'<a rel="prev" href="{url(prev)}">← {titles.get(prev, name)}</a>'
                            f'<a rel="next" href="{url(nxt)}">{titles.get(nxt, name)} →</a></nav>')
            main = "\n".join(sections)
        page = head + '<main class="docs-content api-content language-content">' + main + "</main>" + footer
        (root / href).write_text(page, encoding="utf-8")
