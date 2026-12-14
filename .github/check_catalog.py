"""Check the public reading paths without changing any reviewed material."""

import json
import re
from pathlib import Path
from urllib.parse import unquote, urlsplit

ROOT = Path(__file__).resolve().parents[1]


def local_links(page, text=None):
    if text is None:
        text = page.read_text(encoding="utf-8")
    for href in re.findall(r"\]\(([^)]+)\)", text):
        url = urlsplit(href)
        if not url.scheme and not url.netloc and url.path:
            yield (page.parent / unquote(url.path)).resolve()


def check(root):
    root = root.resolve()
    home = root / "README.md"
    pages = [home, root / "formal/CONTRIBUTING.md"]
    errors = []
    for section in ("studies", "conjectures", "formal", "archive"):
        index = root / section / "README.md"
        pages.append(index)
        if index not in local_links(home):
            errors.append(f"Link {section}/README.md from the home page")
    for page in pages:
        for target in local_links(page):
            if not target.is_relative_to(root) or not target.exists():
                errors.append(f"{page.relative_to(root)} has a broken local link to {target}")

    studies = root / "studies/README.md"
    text = studies.read_text(encoding="utf-8")
    reviewed = text.partition("## Reviewed Lean claims")[2].partition("\n## ")[0]
    claims = json.loads((root / "formal/claims.json").read_text(encoding="utf-8"))
    expected = {claim["study"] for claim in claims}
    listed = {
        target.relative_to(root).as_posix()
        for target in local_links(studies, reviewed)
        if target.is_relative_to(studies.parent) and target.name == "README.md"
    }
    if expected != listed:
        errors.append(f"Reconcile reviewed studies with formal/claims.json: {sorted(expected ^ listed)}")

    for section in ("studies", "conjectures"):
        directory = root / section
        indexed = set(local_links(directory / "README.md"))
        for folder in directory.iterdir():
            if folder.is_dir() and folder / "README.md" not in indexed:
                errors.append(f"Add and index {folder.relative_to(root)}/README.md")
    return errors


if __name__ == "__main__":
    problems = check(ROOT)
    if problems:
        raise SystemExit("\n".join(problems))
    print("Research indexes, reviewed-study membership and local navigation agree.")
