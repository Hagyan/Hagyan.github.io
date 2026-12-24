# LaTeX downloads and source of truth

The canonical source is [Hagyan/andyspackage](https://github.com/Hagyan/andyspackage).
This website includes a local mirror of selected public package sources, documentation sources,
examples and the Overleaf starter. **Do not edit the mirrored files by hand.**

From a website checkout, refresh the mirror from a clean, committed checkout of the package:

```sh
git clone --depth 1 https://github.com/Hagyan/andyspackage.git /tmp/andyspackage-mirror
python3 scripts/sync_latex.py /tmp/andyspackage-mirror --build-pdfs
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

The website review mirror includes the fresh formatting playground, optional DV/P&C/QEIL proof commentary, and six-file Overleaf starter.
It is pinned to validated package revision `240ff047077ba15197f08484e0c2de9db5752e08` in [package PR #1](https://github.com/Hagyan/andyspackage/pull/1); the manifest records the review dependency. **Merge the package PR first**, then the website PR (or refresh the mirror again from canonical main afterwards). The ordinary workflow checks canonical main, rebuilds every PDF from the matching TeX source, and never automatically merges changes.

Only approved public files belong in this GitHub Pages repository.
