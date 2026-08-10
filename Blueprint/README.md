# Verso blueprint for `FormalGroupLaws.LubinTateTheory`

A [Verso Blueprint](https://github.com/leanprover/verso-blueprint) for the Lubin–Tate part of
this project. Every informal node links to the Lean declaration that formalizes it, so the
dependency graph and the progress summary are computed from the real state of the development
(including which declarations still contain `sorry`).

## Building

```bash
lake exe vbp build            # writes _out/site/html-multi/
lake exe vbp build --serve    # same, then serves it on http://localhost:8000
lake exe vbp check            # health check of the generated data
lake exe vbp query stats      # counts by kind/owner/tag
lake exe vbp query all <label>
```

`lake build` still builds only `FormalGroupLaws`; the blueprint is a separate library and is not
part of the default target.

## Layout

| File | Role |
|------|------|
| `Blueprint.lean` | top-level document: includes the chapters, the dependency graph and the summary |
| `Blueprint/Chapters/Series.lean` | §1 up to the constructive lemma (`𝓕 π`, `Phi`) |
| `Blueprint/Chapters/Theorem1.lean` | Theorem 1, equations (4)–(11) |
| `Blueprint/Chapters/Points.lean` | equations (12)(13), `𝒪[L]` integrality, the Galois action |
| `Blueprint/Chapters/Theorem2.lean` | Theorem 2 (a)–(f) |
| `Blueprint/Chapters/Reciprocity.lean` | §2: Lemma 2, `r_π`, (14)(15), Theorem 3 |
| `BlueprintMain.lean` | generator entry point |

## Authoring notes

* Nodes are `:::definition`, `:::lemma_`, `:::theorem`, `:::proof`, each with a stable label.
  Labels drive cross-references, graph nodes and the summary — do not rename them casually.
* Link to Lean with `(lean := "Fully.Qualified.Name")` (comma-separated for several
  declarations). `(uses := "label1, label2")` and inline `{uses "label"}[]` create graph edges;
  `{bpref "label"}[]` links without creating an edge. Proof-only dependencies belong on the
  `:::proof` block.
* Verso markup differs from Markdown: bold is `*bold*`, emphasis is `_emph_`, and a bare `_` in
  a heading or in a group description starts an emphasis span — keep such text plain (this is
  why chapter titles avoid `M_f(L)`-style notation).
* Math is ``$`\pi` `` inline and ``$$`\pi` `` displayed, rendered by KaTeX.

## Toolchain caveat

The project is pinned to `leanprover/lean4:v4.30.0-rc2` to match its Mathlib revision, while the
`v4.30.0` branch of `verso-blueprint` declares `v4.30.0`. Everything builds, but `lake update`
will rewrite `lean-toolchain` to `v4.30.0`, which invalidates the Mathlib cache. After any
`lake update`, restore it:

```bash
cp .lake/packages/mathlib/lean-toolchain ./lean-toolchain
```

`verso-blueprint` maintains one branch per Lean release line (`v4.31.0`, `v4.32.0`, `v4.33.0`,
…); bump the `rev` in `lakefile.toml` together with the toolchain when the project moves.
