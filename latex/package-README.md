# Andy's Package

A modular LaTeX starter for Andrew M. Hagy's mathematics and logic writing.

- andyspackage.sty: notation and optional Kripke/proof-tree commands.
- andysnotes.sty: titles, headings, running headers, theorem counters,
  breakable statement highlights, and prose abbreviations.
- andyspics.sty: TikZ, commutative diagrams, figures, and plots.
- main.tex: an Overleaf project to copy for each new handout.
- formatting-playground.tex: a thoroughly commented, interactive formatting
  reference. Open it as the main document and toggle the marked alternatives;
  it uses the real package APIs, not a second styling implementation.
- docs/quick-start.tex and docs/quick-start.pdf: setup and examples.
- docs/cheatsheet.md and docs/cheatsheet.pdf: custom source, rendered
  symbol, and ordinary LaTeX, generated from docs/commands.psv.
- docs/llm-prompt.txt: reusable instruction for transcribing notes.
- docs/ETIQUETTE.md: living writing, notation, proof-mark, and workflow preferences.
- docs/AUDIT.md: compatibility and design audit with regression instructions.
- examples/proof-marks.tex: examples of directional square marks and casework.
- notes/problems.tex: an uncompiled historical design note. Its final
  command is incomplete; do not input it into a document.
- beamer/README.md: reserved for a future slide theme.

## Start in Overleaf

Upload a ZIP of this project with main.tex and the three .sty files at
its root. Set main.tex as the main document. The default uses pdfLaTeX,
a portable Times-family font, purple accents, invisible section numbers,
visible subsection numbers, and facing-page headers. Recompile.

Keep one master Overleaf project and use Copy Project for a new
assignment. Every copy contains the styles. When you revise a package, copy its updated .sty file into older projects
that need the revision; existing copies do not automatically track the master.
To publish a local edit, commit and push it to the repository. In Overleaf,
replace the matching file in the project with the updated version and recompile.

The printable guides are generated from their `.tex` sources. Rebuild them
with pdfLaTeX after changing the sources. `downloads/AndysPackage-Overleaf-Starter.zip`
is the compact starter project for a new Overleaf document; the full repository
archive contains the documentation and examples as well.

In main.tex, leave one notation line and one style line uncommented.
The lines for book, plain, minimal, and no header are ready for selection by
moving the percent sign. The minimal header shows title, author, date, current
section index, and class; add `studentid=true` and set
`\AndyStudentID{...}` to show a student ID. Page numbers remain in the footer
when `header=none`. The course, assignment, due date, subtitle,
contents, title page, bibliography, and graphics are independent choices.
A zero-indexed page counter is shown by default.

## Interactive formatting playground (recommended for learning)

1. Download [the Overleaf Starter ZIP](downloads/AndysPackage-Overleaf-Starter.zip)
   and create an Overleaf project with **New Project → Upload Project**.
2. Open the project settings and set **Main document** to
   `formatting-playground.tex`; use pdfLaTeX. Recompile once before changing it.
3. The source is organized into numbered selectors. In each exclusive group,
   put `%` before the active line and remove it from **one** alternative, then
   recompile. A line beginning with `%` is ignored by LaTeX. Default choices
   are explicitly labeled so you can revert experiments independently.
4. The repeated material exercises the actual package. Try each header,
   typography, accent, title, box and proof mode on the same sample, not in
   unrelated documents. The optional page-break stress test is deliberately long.
5. When creating your own paper, set the main document back to `main.tex` or
   copy the desired selectors into your own project. The `Play...` switches
   are local to the playground, **not** commands provided by the package.

The playground includes paper/margin settings, optional logic diagrams and
proof trees, all four headers, three font families, black/purple accents,
section numbering/rules, inline or separate title, title metadata, optional
contents/Roman front matter and zero-indexed body, all boxed and unboxed
statement families, nested and split proofs, square marks, optional notation
footnote/appendix, multi-case progress, ornamental divider, prose abbreviations
and optional letter-opening and bibliography examples. All sample references,
identifiers and attribution swatches are illustrative; do not present them as
actual sources or claims of authorship.

[Open the editable playground](formatting-playground.tex) ·
[Preview compiled default](docs/formatting-playground.pdf) ·
[See all command syntax](docs/cheatsheet.md) ·
[Print the quick start](docs/quick-start.pdf).

## Complete command reference: type the exact command

The generated [command cheat sheet](docs/cheatsheet.md) is the full searchable
reference, with generated entries covering all public command names
recognized by the coverage audit, plus environments and options. Every row
contains what the notation prints, the custom source you type, the plain
LaTeX source when available, and an explanation. It has a
[printable PDF](docs/cheatsheet.pdf) and
[editable TeX source](docs/cheatsheet.tex). Rather than keeping a second
diverging table here, the command entries live in
[docs/commands.psv](docs/commands.psv); the
[generator](docs/build_cheatsheet.py) creates both reference sources and
checks that public commands are covered.

### Find a command by purpose

| What you want to type | Full reference section | Representative source |
| --- | --- | --- |
| Parentheses, brackets, norm, sets | [Delimiters](docs/cheatsheet.md#delimiters) | `\parens{x}`, `\norm{v}`, `\set{x,y}` |
| Derivability, satisfaction, forcing | [Logic](docs/cheatsheet.md#logic) | `\Gamma\proves\varphi`, `\Gamma\entails\varphi`, `\Str\satisfies\varphi` |
| Structures, languages and theories | [Metavariables](docs/cheatsheet.md#metavariables) | `\Str`, `\Lang`, `\Th` |
| Functions and relations | [Maps and arrows](docs/cheatsheet.md#maps-and-arrows) | `\inj`, `\surj`, `\isoarrow`, `\iffarrow` |
| Coding and vectors | [Coding and vectors](docs/cheatsheet.md#coding-and-vectors) | `\gcode{\varphi}`, `\harpvec{v}` |
| Frames, models, order | [Kripke and structures](docs/cheatsheet.md#kripke-and-structures) | `\tuple{a,b}`, `\kripkeframe{W}{R}` (optional kripke) |
| Number systems | [Blackboard bold](docs/cheatsheet.md#blackboard-bold) | `\NN`, `\ZZ`, `\QQ`, `\RR`, `\CC` |
| Script and styled letters | [Alphabets](docs/cheatsheet.md#alphabets) | `\MathCal{L}`, `\MathBB{R}`, `\MathBold{v}` |
| Model and set theory operators | [Model and set theory](docs/cheatsheet.md#model-and-set-theory) | `\restrict{f}{A}`, `\dom`, `\Pow{X}` |
| Subset, membership and connectives | [Relations](docs/cheatsheet.md#relations) | `\containedin`, `\emphpropcontainedin`, `\belongsto`, `\aand` |
| Gentzen derivations | [Proof trees](docs/cheatsheet.md#proof-trees) | `\ImpR{A}`, `\Cut{A}` (prooftrees option) |
| Legends and section helpers | [Document helpers](docs/cheatsheet.md#document-helpers) | `\LogicLegend`, `\KripkeLegend`, `\IJSection{Title}` |
| Title, header metadata, proof marks, prose | [Formatting](docs/cheatsheet.md#formatting) | `\AndyMakeTitle`, `\AndyRunningTitle{Short}`, `\AndyGeneralMark[XM]` |
| Page and title conventions | [Standard LaTeX](docs/cheatsheet.md#standard-latex) | `\title{Text}`, `\setcounter{page}{0}` |
| Theorems, boxes, proof and case environments | [Environments](docs/cheatsheet.md#environments) | `\begin{DefinitionBlock}[Name]`, `\begin{CaseProof}{3}` |
| Typography and running-head options | [Style options](docs/cheatsheet.md#style-options) | `header=book`, `font=times`, `sectionrules=true` |

Basic syntax: in math mode (`$...$` or `\[...\]`), type a backslash and
command name, followed by required braces; optional choices are in
square brackets. For example:

```latex
$\RR^* = \RR\setminus\{0\}$,
$\Gamma\entails\varphi$,
$\abs*{\frac{x}{y}}$,
$\set[x\in X,\ \varphi(x)]{x}$.
```

The starred form of a paired delimiter (e.g. `\abs*{...}`) automatically
sizes the delimiter. The optional argument of `\set` places the condition
after the vertical bar; keep its role in mind when typing a set builder.
Do not substitute `\entails` for the distinct judgement `\satisfies`.

### How formatting options combine

Load the notation package **before** the style package; load graphics only
when needed. Choose one value for each of the following independent keys
in one `\usepackage[...]{andysnotes}` declaration (or use the playground's
individual selectors).

| Key | Default | Other values / visible effect |
| --- | --- | --- |
| `header` | `book` | `plain`: simple running head; `minimal`: title, author, date, course, section; `none`: no running head. All retain centered footer pagination. |
| `font` | `times` | `latinmodern`: Latin Modern; `typewriter`: monospaced prose, traditional math symbols, indentation and looser leading. Times is a portable family, not licensed Times New Roman. |
| `accent` | `purple` | `black`: monochrome headings, rules, marks. |
| `sectionrules` | `true` | `false`: hide the rule beneath the section heading. |
| `showsectionnumbers` | `false` | `true`: print section numbers; hidden numbering still advances the counter. |
| `studentid` | `false` | `true`: show the supplied `\AndyStudentID{...}` in a minimal header only. |
| `bibliography` | `manual` | `angus`: alphabetical BibLaTeX style, needs Biber and `\addbibresource{...}`. |

Examples of valid combinations:

```latex
\usepackage{andyspackage}
\usepackage[header=minimal,font=typewriter,accent=black,
  sectionrules=false,showsectionnumbers=true,studentid=true]{andysnotes}
% \usepackage{andyspics} % only when using this graphics bundle
```

Additional notation switches: `[kripke]` enables the frame/model helpers;
`[prooftrees]` loads bussproofs for the sequent rule macros. Combine them
with `[kripke,prooftrees]` if needed; `[ii]` and `[ij]` are compatible
older options, with `[ij]` also enabling legends via `\IJSection{...}`.
`[numberedthms]` is obsolete; statement styling belongs to andysnotes.

#### Title and pagination

The minimal title setup is `\title{...} \author{...} \date{}` in the
preamble and `\AndyMakeTitle` after `\begin{document}`. Use
`\AndySubtitle`, `\AndyCourse`, `\AndyAssignment`, `\AndyDue`,
`\AndyAffiliation`, and `\AndyRunningTitle` with one braced argument,
as needed. For a separate cover use `\AndyMakeTitlePage` **instead**.
Start Arabic page numbering at zero with `\setcounter{page}{0}`, or
after Roman front matter use `\AndyStartBodyPages`. To begin at 1, set the
counter to 1 after the page-numbering command. `header=none` retains
a page-number footer; it is not equivalent to standard `\pagestyle{empty}`.
Long minimal headers with course and ID need extra height; use
`\geometry{headheight=58pt}` after loading andysnotes if fancyhdr warns.
The playground does so by default for its deliberately full metadata.

#### Statements and proofs

Type the environment name in both matching begin/end commands. Most ordinary
statement environments have their corresponding capitalized boxed variants
(e.g. `definition` / `DefinitionBlock`). The optional bracketed argument is a
label printed as part of the statement heading, not a cross-reference key.
Use `\label{...}` separately when needed.

- Shared local sequence: definition, lemma, proposition, claim, example,
  remark, note, exercise, chaff, aside (plus their Block variants).
- Separate theorem and conjecture counters: theorem / TheoremBlock and
  conjecture / ConjectureBlock. Corollary / CorollaryBlock is a Roman suffix
  under the theorem.
- `proof` is ordinary proof formatting; `ProofBlock` inserts thin separators
  and remains breakable when nested in a boxed statement.

```latex
\begin{TheoremBlock}[Example]
If $A\containedin B$ and $B\containedin C$, then $A\containedin C$.
\begin{ProofBlock}
Let $x\belongsto A$. Then $x\belongsto B$ and $x\belongsto C$.
\end{ProofBlock}
\end{TheoremBlock}
```

**Provenance is separate from the box fill.** Ordinary proofs default to
striped QED. Do not silently use QED for machine-generated demonstrations;
replace the QED symbol with an honestly applicable provenance label, for
example `\AndySetProofMark{general}{XM}` for a
substantially machine-generated sample. Choose the appropriate hollow,
striped, or solid mark based on source-following, generality, or originality,
not the provenance tag. For biconditionals use
`\begin{IffForwardProof}[XM]` and `\begin{IffBackwardProof}[XM]` for
machine-generated demonstrations, individually selecting the actual tag
for authored proofs. `CaseProof{N}` (with `\begin{CaseProof}{N}`)
contains exactly N `AndyCase` environments, numbered in lower-case Roman
numerals. The case-progress fraction is not itself an authorship marker. Add an optional tag with `\begin{CaseProof}[XM]{N}`. Nested casework preserves the outer counter; extra cases raise an error and missing cases warn.

**Migration:** replace the old embedded `andysnotes.sty` (and matching `andyspackage.sty`) in every Overleaf project. Older snapshots gave gravestone-shaped marks; `\tombstone`, `\qedsymbol` and `\AndyTombstoneFootnote` now use or explain the square convention. Set `proofmark=hollow|general|solid` and `proofprovenance=QED|XM|AXM|none` in package options, or use `\AndySetProofMark{solid}{AXM}` locally. Explicit tags override the default. Empty tags or `none` omit attribution; do not use that to conceal assistance.
See [proof etiquette](docs/ETIQUETTE.md) for the exact distinctions.

#### Optional playful commentary

Commentary is a third independent choice: it does not change the square's
fill or the QED/XM/AXM provenance tag.

| Label | Meaning | Explicit mark example |
| --- | --- | --- |
| DV | *Divina voluntate*: the crucial insight seemed to arrive miraculously. | `\AndyDV[XM][general]` |
| P&C | *Panem et circenses* (Juvenal): spectacle over substance. | `\AndyPC[AXM][hollow]` |
| QEIL | *Quod erat in Libro*: a tongue-in-cheek reference to Erdős's Book, for an unimprovable or comically obvious proof. | `\AndyQEIL[QED][solid]` |

The optional arguments are actual provenance, then contribution fill;
omitting either inherits the corresponding default. These examples are
illustrative, not actual provenance assertions. For an ordinary or
directional proof ending, call `\AndySetProofComment{DV}` inside the proof,
before it ends, or within a surrounding group. Use `PC` in source to
print P&C safely, and `none` to reset. A commentary label is printed on its
own line below the attribution; it never substitutes for attribution.

#### Common troubleshooting

- Undefined control sequence: check the [command reference](docs/cheatsheet.md),
  whether the command is math-only and whether its optional package switch is
  enabled. Do not invent an alias.
- Two conflicting style declarations: there should be one andysnotes load;
  in the playground, leave exactly one option active in each selector.
- A changed heading/contents reference is stale: recompile twice.
- Missing images: use `andyspics` only as needed; upload image files alongside
  the project. The playground's optional diagram uses no external assets.
- For the Angus bibliography mode, use Biber and the sample
  `docs/references.bib` only as a placeholder; replace its fictitious record
  before using the result in real work.
- For a long proof inside a theorem box, use ProofBlock rather than nesting
  another framed box; test the playground's optional long section.

## Proof marks and style preferences

See [docs/ETIQUETTE.md](docs/ETIQUETTE.md) for the living style guide and
[examples/proof-marks.tex](examples/proof-marks.tex) for the proof-box API.
Proof endings are square shaded boxes: hollow for source-following proofs,
striped for general proofs, and solid purple for highly original work.
Directional fills and arbitrary finite case-progress fills use the same
45-degree hatch.

The default is a portable Times-family face with purple accents. Choose
`font=latinmodern` for Latin Modern or `font=typewriter` for the alternate
inspired by the supplied 1967 dissertation. Typewriter mode pairs monospaced
prose with traditional mathematical symbols while preserving Times as default.

## Existing documents

The original six-argument \AndyTitle still works; new documents use
\title, \author, optional \AndyCourse/\AndyDue, and
\AndyMakeTitle or \AndyMakeTitlePage. The old [ii] option is
accepted as a Kripke option. ProofBlock now uses slender separators
rather than a second nested frame, allowing a long proof to cross a page.

The notation package no longer creates theorem environments on its own.
Load andysnotes for theorems, definitions, and boxes. Proof trees need
the [prooftrees] option of andyspackage.

## Reference styles

For the recommended Angus-inspired alphabetic bibliography, see
docs/bibliography-biblatex.tex and docs/references.bib. This optional
version uses Biber; it is not loaded by the default handout. Replace
the sample .bib record before citing it. For a one-off handout, a
manual thebibliography list is also available in main.tex.

## Updating the command library

1. Add a documented public command to the relevant `.sty` file.
2. Add a mapping and a brief semantic note in `docs/commands.psv`,
   then run `python3 docs/build_cheatsheet.py` to regenerate both source
   formats; compile `docs/cheatsheet.tex` for the printable PDF.
3. Update docs/symbols.tex if the symbol needs an explanation beyond
   a one-line mapping.
4. Compile main.tex, formatting-playground.tex, the quick start, and
   examples/pagebreak-demo.tex. The default playground preview belongs at
   `docs/formatting-playground.pdf`.
5. Regenerate the compact Overleaf starter using `python3 docs/build_starter.py`;
   it includes the playground, and uses only the approved explicit list of files.
6. Update the master Overleaf project and make a versioned repository
   commit when the change is ready.

This is a reviewable working version. Package and title names can be
revised before the first public release.

