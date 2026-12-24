# LaTeX downloads and source of truth

The canonical source is [Hagyan/andyspackage](https://github.com/Hagyan/andyspackage).
This website includes a local mirror of selected public package sources, documentation sources,
examples and the Overleaf starter. **Do not edit the mirrored files by hand.**

From a website checkout, refresh the mirror from a clean, committed checkout of the package:

```sh
git clone --depth 1 https://github.com/Hagyan/andyspackage.git /tmp/andyspackage-mirror
python3 scripts/sync_latex.py /tmp/andyspackage-mirror
git diff --check
git status --short
```

The script copies an explicit allowlist and records the canonical commit in
`latex/source-revision.json`. Review and commit the change, then publish through the usual
website workflow. The weekly and manually dispatched GitHub workflow stages this mirror on a review branch;
it never auto-merges into the public site. Compiled guides and the two-page preview are rebuilt from the matching
canonical TeX sources, not copied from stale checked-in PDFs. The CI workflow installs TeX Live
and Poppler and aborts before proposing a revision if compilation fails. For manual refresh,
pass `--build-pdfs` to the mirror script.
The snippet studio obtains current notation from the canonical repository when available.

Only approved public files belong in this GitHub Pages repository.
