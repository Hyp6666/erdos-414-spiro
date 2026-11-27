"""Check the project's Lean proofs and the local links in its research notes."""

import re
import subprocess
import tempfile
import unicodedata
from pathlib import Path
from urllib.parse import unquote, urlsplit


ROOT = Path(__file__).resolve().parents[1]
STANDARD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def check_lean():
    files = sorted([ROOT / "Spiro.lean", *(ROOT / "Spiro").glob("*.lean")])
    imports = []
    names = []
    for file in files:
        imports.append("import " + ".".join(file.relative_to(ROOT).with_suffix("").parts))
        scopes = []
        for line_num, line in enumerate(file.read_text().splitlines(), 1):
            if re.search(r"\b(sorry|admit|sorryAx)\b|^\s*(?:private\s+)?axioms?\b", line):
                raise ValueError(f"{file.name}:{line_num} contains a proof placeholder or axiom")
            scope = re.match(r"^(namespace|section) (\S+)", line)
            if scope:
                scopes.append(scope.groups())
            elif line.startswith("end "):
                kind, name = scopes.pop()
                assert line.split()[1] == name
            else:
                decl = re.match(r"^(?:theorem|lemma)\s+([^\s:{(]+)", line)
                if decl:
                    prefix = [name for kind, name in scopes if kind == "namespace"]
                    names.append(".".join(prefix + [decl[1]]))
        assert not scopes, file
    assert len(names) == len(set(names))
    with tempfile.TemporaryDirectory() as tmp:
        job = Path(tmp) / "PrintProjectAxioms.lean"
        job.write_text("\n".join(imports + ["#print axioms " + name for name in names]) + "\n")
        run = subprocess.run(["lake", "env", "lean", str(job)], cwd=ROOT,
                             stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        if run.returncode:
            raise RuntimeError(run.stdout)
    reports = re.findall(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", run.stdout)
    assert sorted(name for name, _ in reports) == sorted(names), run.stdout
    used = {ax.strip() for _, row in reports for ax in row.split(",") if ax}
    assert used <= STANDARD_AXIOMS, used
    print(f"{len(files)} Lean files checked, {len(names)} public theorems audited with #print axioms.")
    print("Axioms used: " + ", ".join(sorted(used)))


def headings(file):
    anchors = set()
    for line in file.read_text().splitlines():
        if not re.match(r"^#{1,6} ", line):
            continue
        title = line.lstrip("# ").strip().lower()
        slug = "".join(char for char in title
                       if char in "-_ " or unicodedata.category(char)[0] in "LMN").replace(" ", "-")
        anchor = slug
        i = 0
        while anchor in anchors:
            i += 1
            anchor = f"{slug}-{i}"
        anchors.add(anchor)
    return anchors


def check_links():
    docs = sorted([*ROOT.glob("*.md"), *(ROOT / "notes").rglob("*.md")])
    anchors = {path: headings(path) for path in docs}
    checked = 0
    for doc in docs:
        prose = re.sub(r"^~~~.*?^~~~|^```.*?^```", "", doc.read_text(), flags=re.M | re.S)
        prose = re.sub(r"\\\[[\s\S]*?\\\]|\\\([\s\S]*?\\\)|\$\$[\s\S]*?\$\$|\$[^$\n]*\$", "", prose)
        for raw in re.findall(r"\[[^\]\n]*\]\(([^)\s]+)\)", prose):
            url = urlsplit(raw)
            if url.scheme or url.netloc:
                continue
            target = (doc.parent / unquote(url.path)).resolve() if url.path else doc
            assert target.is_file(), f"{doc.name}: missing {raw}"
            if url.fragment:
                assert unquote(url.fragment) in anchors.get(target, set()), f"{doc.name}: missing {raw}"
            checked += 1
    print(f"{len(docs)} Markdown files and {checked} internal link occurrences checked.")


if __name__ == "__main__":
    check_lean()
    check_links()
