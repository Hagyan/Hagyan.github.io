#!/usr/bin/env python3
"""Refresh the public mirror from a clean checkout of Hagyan/andyspackage.

The ordinary sync compiles guides from the selected canonical revision. During
review only, --copy-reviewed-pdfs COMMIT copies already validated tracked PDFs
from that exact commit, identifying the prerelease dependency in the manifest.
"""
import argparse, json, shutil, subprocess, tempfile
from pathlib import Path

p = argparse.ArgumentParser()
p.add_argument("source", type=Path)
modes = p.add_mutually_exclusive_group()
modes.add_argument("--build-pdfs", action="store_true")
modes.add_argument("--copy-reviewed-pdfs", metavar="COMMIT")
a = p.parse_args()
src = a.source.resolve()
dest = Path(__file__).resolve().parents[1] / "latex"
files = {
    "README.md": "package-README.md",
    "andyspackage.sty": "symbols/andyspackage.sty",
    "andysnotes.sty": "formatting/andysnotes.sty",
    "andyspics.sty": "graphics/andyspics.sty",
    "docs/quick-start.tex": "docs/quick-start.tex",
    "docs/cheatsheet.md": "docs/cheatsheet.md",
    "docs/cheatsheet.tex": "docs/cheatsheet.tex",
    "docs/ETIQUETTE.md": "docs/ETIQUETTE.md",
    "docs/commands.psv": "docs/commands.psv",
    "docs/llm-prompt.txt": "docs/llm-prompt.txt",
    "docs/AUDIT.md": "docs/AUDIT.md",
    "formatting-playground.tex": "formatting/formatting-playground.tex",
    "examples/proof-marks.tex": "examples/proof-marks.tex",
    "examples/proof-mark-regression.tex": "examples/proof-mark-regression.tex",
    "examples/pagebreak-demo.tex": "examples/pagebreak-demo.tex",
    "downloads/AndysPackage-Overleaf-Starter.zip": "downloads/AndysPackage-Overleaf-Starter.zip",
}
pdfs = {
    "quick-start": "docs/quick-start.tex",
    "cheatsheet": "docs/cheatsheet.tex",
    "formatting-playground": "formatting-playground.tex",
}
rev = subprocess.check_output(["git", "-C", str(src), "rev-parse", "HEAD"], text=True).strip()
if subprocess.check_output(["git", "-C", str(src), "status", "--porcelain", "--untracked-files=no"], text=True).strip():
    raise SystemExit("Source checkout is dirty; use a committed canonical revision.")
if a.copy_reviewed_pdfs and a.copy_reviewed_pdfs != rev:
    raise SystemExit("Reviewed PDF commit does not match checked-out commit.")
old_path = dest / "source-revision.json"
old = json.loads(old_path.read_text()) if old_path.exists() else {}
if not a.build_pdfs and not a.copy_reviewed_pdfs and old.get("commit") != rev:
    raise SystemExit("Source revision changed: rerun with --build-pdfs to avoid stale PDFs.")
for f in files:
    if not (src / f).is_file():
        raise FileNotFoundError(f"Canonical revision missing {f}; merge the package PR before the website sync.")
manifest = {"repository": "Hagyan/andyspackage", "commit": rev, "files": files}
with tempfile.TemporaryDirectory() as work:
    build = Path(work)
    if a.build_pdfs:
        for name, source in pdfs.items():
            for _ in range(2):
                subprocess.run(["pdflatex", "-interaction=nonstopmode", "-halt-on-error", f"-output-directory={build}", source], cwd=src, check=True)
        pdf_note = "Rebuilt from matching canonical TeX sources; not copied from potentially stale upstream PDFs."
    elif a.copy_reviewed_pdfs:
        for name in pdfs:
            source = src / "docs" / f"{name}.pdf"
            subprocess.run(["git", "-C", str(src), "ls-files", "--error-unmatch", f"docs/{name}.pdf"], check=True, stdout=subprocess.DEVNULL)
            shutil.copyfile(source, build / f"{name}.pdf")
        pdf_note = "Validated tracked PDFs copied from this exact package review commit; preview extracted here."
        manifest["review_dependency"] = {"pull_request": "https://github.com/Hagyan/andyspackage/pull/1", "instruction": "Merge package PR first, then website PR (or refresh from canonical main afterwards)."}
    else:
        for key in ("generated_pdfs", "review_dependency"):
            if key in old: manifest[key] = old[key]
        pdf_note = None
    if pdf_note:
        subprocess.run(["pdfseparate", "-f", "1", "-l", "2", str(build/"quick-start.pdf"), str(build/"page-%d.pdf")], check=True)
        subprocess.run(["pdfunite", str(build/"page-1.pdf"), str(build/"page-2.pdf"), str(build/"quick-start-preview.pdf")], check=True)
        generated = [f"docs/{name}.pdf" for name in (*pdfs, "quick-start-preview")]
        for f in generated:
            shutil.copyfile(build / Path(f).name, dest / f)
        manifest["generated_pdfs"] = {"source_commit": rev, "files": generated, "note": pdf_note}
for f, d in files.items():
    out = dest / d
    out.parent.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(src / f, out)
old_path.write_text(json.dumps(manifest, indent=2) + "\n")
print("Mirrored", len(files), "public files from", rev)
