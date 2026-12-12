"""Execute the published single-file and project recipes in isolated directories."""
import html
from pathlib import Path
import re
import shlex
import subprocess
import sys
import tempfile


def check(page, binary):
    section = page.read_text(encoding="utf-8").split('<section id="hello"', 1)[1].split("</section>", 1)[0]
    source = re.search(r'<code class="language-anima">(.*?)</code>', section, re.S)[1]
    for recipe in ("single", "project"):
        block = re.search(fr'<code data-quickstart="{recipe}">(.*?)</code>', section, re.S)[1]
        with tempfile.TemporaryDirectory() as tmp:
            cwd = Path(tmp)
            if recipe == "single":
                (cwd / "hello.anm").write_text(html.unescape(source) + "\n", encoding="utf-8")
            outputs = []
            for line in html.unescape(block).splitlines():
                args = shlex.split(line)
                if args == ["cd", "myproj"]:
                    cwd /= "myproj"
                    continue
                if args[0] == "anima":
                    args[0] = binary
                elif args not in (["./hello"], ["./build/myproj"]):
                    raise ValueError(f"unexpected command in {page}: {line}")
                output = subprocess.check_output(args, cwd=cwd)
                if args[1:2] == ["run"] or args[0] != binary:
                    outputs.append(output)
            if len(outputs) != 2 or outputs[0] != outputs[1] or b"Hello, Anima!" not in outputs[0]:
                raise ValueError(f"{page}: {recipe} VM/native output mismatch: {outputs}")


if __name__ == "__main__":
    for path in ("site/quickstart.html", "site/zh/quickstart.html"):
        check(Path(path), str(Path(sys.argv[1]).resolve()))
