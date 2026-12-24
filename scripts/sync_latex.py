#!/usr/bin/env python3
"""Refresh the local public mirror from a checked-out canonical andyspackage.
Only these public paths are copied. A Git commit identifies the source revision.
PDFs are rebuilt from the canonical TeX sources when their revision changes.
"""
import argparse, json, shutil, subprocess, tempfile
from pathlib import Path
p=argparse.ArgumentParser();p.add_argument("source",type=Path);p.add_argument("--build-pdfs",action="store_true");a=p.parse_args()
src=a.source.resolve(); root=Path(__file__).resolve().parents[1]; dest=root/"latex"
files={"andyspackage.sty":"symbols/andyspackage.sty","andysnotes.sty":"formatting/andysnotes.sty","andyspics.sty":"graphics/andyspics.sty","docs/quick-start.tex":"docs/quick-start.tex","docs/cheatsheet.md":"docs/cheatsheet.md","docs/cheatsheet.tex":"docs/cheatsheet.tex","docs/ETIQUETTE.md":"docs/ETIQUETTE.md","docs/commands.psv":"docs/commands.psv","docs/llm-prompt.txt":"docs/llm-prompt.txt","examples/proof-marks.tex":"examples/proof-marks.tex","downloads/AndysPackage-Overleaf-Starter.zip":"downloads/AndysPackage-Overleaf-Starter.zip"}
rev=subprocess.check_output(["git","-C",str(src),"rev-parse","HEAD"],text=True).strip()
if subprocess.check_output(["git","-C",str(src),"status","--porcelain","--untracked-files=no"],text=True).strip(): raise SystemExit("Source checkout is dirty; use a committed canonical revision.")
old=json.loads((dest/"source-revision.json").read_text()) if (dest/"source-revision.json").exists() else {}
if not a.build_pdfs and old.get("commit")!=rev and (dest/"docs"/"quick-start.pdf").exists(): raise SystemExit("Source revision changed: rerun with --build-pdfs to avoid stale PDFs.")
for f in files:
    if not (src/f).is_file(): raise FileNotFoundError(f)
for f,d in files.items():
    out=dest/d; out.parent.mkdir(parents=True,exist_ok=True); shutil.copyfile(src/f,out)
manifest={"repository":"Hagyan/andyspackage","commit":rev,"files":files}
if a.build_pdfs:
    with tempfile.TemporaryDirectory() as work:
        build=Path(work)
        for name in ("quick-start","cheatsheet"):
            for _ in range(2): subprocess.run(["pdflatex","-interaction=nonstopmode","-halt-on-error",f"-output-directory={build}",f"docs/{name}.tex"],cwd=src,check=True)
        subprocess.run(["pdfseparate","-f","1","-l","2",str(build/"quick-start.pdf"),str(build/"page-%d.pdf")],check=True)
        subprocess.run(["pdfunite",str(build/"page-1.pdf"),str(build/"page-2.pdf"),str(build/"quick-start-preview.pdf")],check=True)
        for name in ("quick-start","cheatsheet","quick-start-preview"): shutil.copyfile(build/f"{name}.pdf",dest/"docs"/f"{name}.pdf")
    manifest["generated_pdfs"]={"source_commit":rev,"files":["docs/quick-start.pdf","docs/cheatsheet.pdf","docs/quick-start-preview.pdf"],"note":"Built from canonical TeX sources; not copies of stale tracked upstream PDFs."}
elif old.get("commit")==rev and "generated_pdfs" in old: manifest["generated_pdfs"]=old["generated_pdfs"]
(dest/"source-revision.json").write_text(json.dumps(manifest,indent=2)+"\n")
print("Mirrored",len(files),"public files from",rev)
