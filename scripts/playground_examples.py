"""Stage the exact repository examples and complete single-file documentation snippets."""
import html
import json
from pathlib import Path
import re
from textwrap import dedent, indent


STDIN = {
    "elevator": "up 2\ndown 7\ngo 0 5\nstatus\nrun\nquit\n",
    "txn_kv": "set a 1\nbegin\nset a 2\nget a\nrollback\nget a\nquit\n",
    "blackjack": "bet 10\nh\nchips\nquit\n",
    "holdem": "deal\nc\nb\nc\nc\nc\nquit\n",
    "connect4": "7\n5\n4\n6\n4\n5\n5\n2\n3\n",
}


def main(body):
    return "\ndef main() -> int:\n" + indent(body.strip(), "    ") + "\n    return 0\n"


def complete(key, code, snippets):
    """Supply omitted declarations and sample arguments, keeping the snippet editable."""
    case = re.sub(r"-(en|zh)$", "", key).split("-", 1)[1]
    if case == "bridge":
        bridge = Path("examples/single_lane_bridge.anm").read_text(encoding="utf-8")
        cars = bridge[bridge.index("machine RedCar"):bridge.index("## Bridge controller")]
        properties = bridge[bridge.index("property OneWaySafety"):bridge.index("progress BlueProgress")]
        return cars + ("" if "property OneWaySafety" in code else properties + "\n") + code
    if case == "imports":
        code = re.sub(r'^import "\./', '# Local only: import "./', code, flags=re.M)
        return code + main('print("Modules loaded")')
    if case == "banner":
        return code + main('print(banner("Anima", 3))')
    if case == "aliases":
        return "entity User:\n    id: int\n\n" + code + main("p: Port = 443\nprint(p)")
    if case in ("ranges", "range"):
        prefix, _, loop = code.partition("i: int[")
        return prefix + main("i: int[" + loop + "\nprint(i)")
    if case == "pipeline":
        return main(code + "\nprint(total)")
    if case == "assignment":
        return "entity Account:\n    balance: int\n" + main(
            "xs = [0]\nacc = Account(100)\namt = 10\n" + code + "\nprint(x, y, xs, acc.balance)")
    if case in ("statements", "for", "while", "match"):
        setup = {
            "for": "sum = 0\nitems = [3, 5]",
            "while": "n = 5",
            "match": "res: Result[int, str] = Ok(42)",
            "statements": "total = 0\nitems = [3, 5]\nn = 5\nres: Result[int, str] = Ok(42)",
        }
        result = {"for": "sum", "while": "n", "match": "label", "statements": "total, n, label"}
        return main(f"{setup[case]}\n{code}\nprint({result[case]})")
    if case in ("contracts", "payment"):
        escrow = Path("examples/escrow_service.anm").read_text(encoding="utf-8")
        account = escrow[escrow.index("type Money"):escrow.index("## An order")]
        if case == "contracts":
            return account + code + main("acc = Account(1000, 0)\nprint(lock_funds(mut acc, 250))")
        deps = escrow[escrow.index("type Money"):escrow.index("## Safety property")]
        deps = deps.replace("990_000", "1_000_000")
        return deps + code + main("acc = Account(1000, 0)\nprint(run_workflow ProcessPayment(mut acc, 250))")
    if case == "entities":
        return "entity LineItem:\n    id: int\n\n" + code + main("print(Customer(1).id)")
    if case == "adt":
        return code + main("print(Circle(2))")
    if case == "sum":
        return code + main("print(total_positive([1, 2, 3]))")
    if case == "udp" and code.startswith("match"):
        return "import std.socket as sock\nimport std.bytes as bytes\n" + main(code)
    if case == "argparse":
        return code.replace('ap.parse("copy", specs)',
                            'ap.parse_args("copy", specs, ["-v", "--count=3", "data.txt"])')
    if case in ("clamp", "module"):
        lang = key.split("-")[-1]
        helper = snippets["quickstart-clamp-" + lang]
        caller = snippets["quickstart-module-" + lang]
        return helper + "\n" + re.sub(r'^import "\./math_utils.anm".*$', '# Inlined above for the Playground.',
                                      caller, flags=re.M).replace("math.clamp(", "clamp(")
    if case == "unassigned":
        return """workflow Branch(flag: bool) -> int:
    verify: sound, 1_safe
    start -> test:
        ok = flag
    choice after test:
        when ok -> yes
        when not ok -> no
""" + indent(code, "    ")
    return code


def write_catalog(out):
    catalog = {}
    for source in sorted(Path("examples").rglob("*.anm")):
        relative = source.relative_to("examples")
        key = "-".join(relative.with_suffix("").parts)
        if key in catalog:
            raise ValueError(f"duplicate example key: {key}")
        code = source.read_text(encoding="utf-8")
        catalog[key] = dict(title=relative.as_posix(), code=code, stdin=STDIN.get(key, ""),
                            checkOnly=bool(re.search(r"^import std\.(?:socket|fs)\b", code, re.M)))

    snippets = {}
    links = set()
    for page in [Path("README.md"), *Path("docs").rglob("*.md"), *Path("site").rglob("*.html")]:
        text = page.read_text(encoding="utf-8")
        links.update(re.findall(r'(?:#example=|data-pg-example=")([\w-]+)', text))
        if page.suffix == ".html":
            if re.search(r'href="[^"]*/examples/[^"]+\.anm', text):
                raise ValueError(f"{page}: use a Playground link for example source")
            blocks = re.findall(r'<pre data-pg-example="([\w-]+)"><code[^>]*>(.*?)</code>', text, re.S)
            blocks = [(key, html.unescape(body)) for key, body in blocks]
        else:
            blocks = []
            for block in re.finditer(r"^( *)```(\w*)\n(.*?)^\1```\s*$", text, re.M | re.S):
                link = re.match(r"\s*\[Try in Playground\]\([^)]*#example=([\w-]+)\)", text[block.end():])
                if link:
                    blocks.append((link[1], dedent(block[3])))
                elif block[2] in ("anima", "anm"):
                    raise ValueError(f"{page}: missing Playground link after Anima block")
        for key, body in blocks:
            if key in catalog:
                continue
            if key in snippets:
                raise ValueError(f"{page}: duplicate snippet {key}")
            snippets[key] = body.strip() + "\n"

    for key, body in snippets.items():
        code = complete(key, body, snippets)
        stdin = "call 7\nquit\n" if key.startswith("quickstart-elevator-") else ""
        if key == "doc-io" or key.startswith("stdlib-echo-"):
            stdin = "hello\nquit\n"
        catalog[key] = dict(code=code, stdin=stdin,
                            checkOnly="sock.bind_udp(" in code or "fs.open(" in code
                            or key.startswith("stdlib-requests-"))
    if missing := links - catalog.keys():
        raise ValueError(f"missing Playground examples: {sorted(missing)}")
    (out / "examples.json").write_text(json.dumps(catalog, ensure_ascii=False), encoding="utf-8")
