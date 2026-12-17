"""Stage GitHub Pages with content-versioned asset URLs, including worker imports."""
from hashlib import sha256
from pathlib import Path
import shutil
import subprocess
import sys
from playground_examples import write_catalog
from stdlib_reference import write_reference
from language_reference import write_language_reference


def version_urls(root, page, urls):
    text = page.read_text(encoding="utf-8")
    quote = '"' if page.suffix == ".html" else "'"
    for url in urls:
        asset = root / Path(url).name
        digest = sha256(asset.read_bytes()).hexdigest()[:16]
        ref = f"{quote}{url}{quote}"
        if text.count(ref) != 1:
            raise ValueError(f"{page}: expected one reference to {url}")
        text = text.replace(ref, f"{quote}{url}?v={digest}{quote}")
    page.write_text(text, encoding="utf-8")


def build(wasm, out):
    goroot = Path(subprocess.check_output(["go", "env", "GOROOT"], text=True).strip())
    runtime = goroot / "lib/wasm/wasm_exec.js"
    if not runtime.exists():
        runtime = goroot / "misc/wasm/wasm_exec.js"
    shutil.copytree("site", out)
    shutil.copyfile(wasm, out / "anima.wasm")
    shutil.copyfile(runtime, out / "wasm_exec.js")
    write_catalog(out)
    write_reference(out)
    write_language_reference(out, False)
    write_language_reference(out / "zh", True)

    # Hash dependencies first so a new WASM binary changes the worker and page URLs.
    version_urls(out, out / "playground-worker.js", ["./wasm_exec.js", "./anima.wasm"])
    version_urls(out, out / "playground.js", ["../playground-worker.js", "./playground-worker.js",
                                             "../examples.json", "./examples.json"])
    for directory, prefix in [(out, "./"), (out / "zh", "../")]:
        for page in directory.glob("*.html"):
            urls = [prefix + "styles.css", prefix + "app.js"]
            if page.name == "playground.html":
                urls.append(prefix + "playground.js")
            version_urls(out, page, urls)


if __name__ == "__main__":
    build(Path(sys.argv[1]), Path(sys.argv[2]))
