# Package consistency audit

This review compares the November 18 canonical package with the formatting
and proof-writing conventions agreed in earlier design discussions. It
keeps existing compatible notation and changes the parts that otherwise
caused older project copies and generated documentation to diverge.

| Convention | Previous canonical source | This revision |
| --- | --- | --- |
| Proof closing square | Square renderer present; old gravestone implementation still circulates in embedded project copies; lowercase compatibility spelling absent | One renderer for `\tombstone`, ordinary proof endings, hollow, striped and solid marks. Migration instructions. |
| Shape/directional fill | Forward upper-left; backward lower-right; square geometry and 45-degree hatch | Retained final agreed direction; checked visually. |
| Casework | Any positive declared N; diagonal equal-area progression from lower-right | Preserved geometry; optional independent provenance, nested counters, validation of excessive/negative counts and warning for incomplete casework. |
| Contribution vs attribution | Three fills and independent tag on explicit marks | Ordinary default configurable by package options or scoped command; both directional proofs inherit configurable provenance; examples distinguish demonstration and factual attribution. |
| Proof notes | Footnote and addendum, legacy footnote alias | Preserved, documented in playground; prompt explicitly requires truthful provenance. |
| Headers and titles | Book/plain/minimal/none, optional student ID/class/date/title, running section index, page footer; optional title page/TOC | Preserved; interactive toggles and header-height guidance; portable Times-family default (not exact proprietary Times New Roman); typewriter/Latin Modern options. |
| Sectioning and theorem counters | Hidden main section numbers by default, subsection numbering, shared statement counter across boxed/unboxed variants, separate theorem/conjecture and theorem-local corollary | Preserved and demonstrated in playground, including optional multipage proof within highlight box. |
| Logical notation | Notation/style/pictures split; semantic/syntactic consequence, Kripke helpers, number-system aliases and natural number conventions | Preserved; generated reference audits public commands; optional packages remain optional. |
| User onboarding | Starter and source guides present; guide PDFs stale | Synchronized PDFs; complete commented formatting playground, detailed README, reproducible starter archive and LLM prompt. |

The normal square measures 0.62 em per side, not a rectangle; partial
fills describe fraction of **area**, not fraction of diagonal distance.
The forward arrow fills from top-left; the backward arrow and casework
fill from bottom-right. Labels QED, XM and AXM describe provenance, not
novelty; use a source citation when appropriate. None is for neutral
demonstrations or non-attribution contexts, not for concealing assistance.

## Reproduce the audit

Run from the repository root with a full TeX Live installation:

```sh
python3 docs/build_cheatsheet.py
for src in main.tex examples/notation-demo.tex examples/pagebreak-demo.tex \
  examples/proof-marks.tex examples/proof-mark-regression.tex \
  docs/quick-start.tex docs/cheatsheet.tex formatting-playground.tex; do
  pdflatex -interaction=nonstopmode -halt-on-error "$src"
  pdflatex -interaction=nonstopmode -halt-on-error "$src"
done
python3 docs/build_starter.py
git diff --check
```

The proof-mark regression page exercises the actual legacy spelling,
ordinary QED symbol, three fill conventions, locally scoped defaults,
explicit tag override, directional marks, five equal-area increments,
nested casework and restored counters. The formatting playground contains
comment switches for comparing major styles. Optional Latin Modern,
bussproofs and Angus/Biber variants require those TeX Live components.
Exact Times New Roman needs appropriately licensed font files. No
standalone mobile renderer changes are part of this package revision;
the mobile renderer should consume the same canonical style files rather
than carry a divergent copy.


December follow-up: add optional DV, P&C and QEIL commentary on a distinct
third axis, retaining the ordinary square and the selected provenance.
No commentary appears by default.
