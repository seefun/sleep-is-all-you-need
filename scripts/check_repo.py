"""Check the public file list and local Markdown links, including from a ZIP."""
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parents[1]
PDFS = {
    "paper/Sleep-Is-All-You-Need.pdf",
    "paper/Sleep-Is-All-You-Need.zh-en.pdf",
}
DOCS = {"README.md", "README.zh-CN.md", "REFERENCE.md"}


def distribution():
    if (ROOT / ".git").exists():
        # Inspect the index, so a local ignored draft does not become part of the release.
        data = subprocess.check_output(["git", "ls-files", "-z"], cwd=ROOT)
        return set(data.decode().split("\0")) - {""}
    return {p.relative_to(ROOT).as_posix() for p in ROOT.rglob("*")
            if p.is_file() and not {".lake", "__pycache__"}.intersection(p.parts)}


def check():
    files = distribution()
    actual = {p for p in files if p.startswith("paper/") or p.lower().endswith(".pdf")}
    if actual != PDFS:
        raise SystemExit(f"Unexpected or missing publication files: {sorted(actual ^ PDFS)}")
    for name in sorted(files):
        path = ROOT / name
        if path.is_symlink() or not path.is_file():
            raise SystemExit(f"Expected an ordinary file: {name}")
        if path.suffix.lower() in {".tex", ".bib", ".sty", ".cls", ".bbl", ".zip", ".bundle", ".tar", ".gz"}:
            raise SystemExit(f"Unexpected manuscript source or archive: {name}")
        if path.match("Sleep-Is-All-You-Need.*.md"):
            raise SystemExit(f"Unexpected manuscript draft: {name}")
        if name in PDFS:
            data = path.read_bytes()
            if not data.startswith(b"%PDF-") or b"%%EOF" not in data[-128:]:
                raise SystemExit(f"Invalid PDF header or trailer: {name}")
    if not DOCS <= files:
        raise SystemExit(f"Missing documentation: {sorted(DOCS - files)}")
    for name in sorted(DOCS):
        text = (ROOT / name).read_text(encoding="utf-8")
        links = {url.split("#", 1)[0] for url in re.findall(r"\]\(([^)]+)\)", text)}
        local = {x for x in links if x and not x.startswith("https://")}
        if local - files:
            raise SystemExit(f"{name}: broken local links {sorted(local - files)}")
        if name.startswith("README"):
            required = PDFS | (DOCS - {name}) | {"Sleep.lean", "LICENSE"}
            if required - local:
                raise SystemExit(f"{name}: missing links {sorted(required - local)}")
    print("Both PDFs and all local documentation links checked.")


if __name__ == "__main__":
    check()
