---
name: verso-blueprint
description: Work with the Verso blueprint in this repository (the `Blueprint` library, built with `lake exe vbp`). Use when asked to build or serve the blueprint HTML, query Blueprint labels/dependencies/owners/tags/work queues, debug generated graph/summary/preview data, inspect or edit Blueprint source modules, add conservative Blueprint nodes or metadata, or reason about `lake exe vbp` workflows in repositories using `VersoBlueprint`.
---

# Verso Blueprint

## Quick Start

Prefer the project-local helper:

```bash
lake exe vbp discover
lake exe vbp build
lake exe vbp query labels
lake exe vbp check
```

Read `references/vbp.md` when you need exact command behavior, JSON shapes, serve behavior, or fallback commands.

Read `references/authoring-patterns.md` before editing Blueprint source, adding nodes, changing dependencies, or diagnosing authoring syntax.

## Workflow

1. Run `lake exe vbp discover` first to identify the package, generator, top-level Blueprint module, output paths, and chapter candidates.
2. Build with `lake exe vbp build` before querying unless generated output already exists and the user only asks to inspect it.
3. Query with `lake exe vbp query ...`; do not ask users to inspect manifest/cache files directly for normal tasks.
4. Use `lake exe vbp query all <label>` when you need the full agent bundle for one Blueprint node.
5. Edit source conservatively when requested. Preserve stable labels, use existing chapter/module patterns, and keep dependency intent clear.
6. Rebuild or run `lake exe vbp check` after edits. Report changed labels, changed dependency edges, and remaining diagnostics.

## Guardrails

- Treat `_out/site` as the default generated site. Use `--output` only for build destinations and `--site` only for reading an alternate generated site.
- Do not expose `blueprint-manifest.json` or `blueprint-html-cache.json` as the normal interface; `vbp query` and `vbp check` are the normal interface.
- Treat all `vbp query` JSON shapes as unstable. They are for current agent consumption, not a compatibility promise.
- Use `uses` only for mathematical dependency edges. Use `bpref` for prose links that should not affect the graph.
- Keep statement and proof dependencies separate. Statement blocks use statement-side `uses`; `:::proof` blocks use proof-side `uses`.
- Prefer small, explicit source patches over broad rewrites. Do not rename labels unless the user asks for a migration and validation plan.
- If `vbp` is unavailable, fall back to the generator commands in `references/vbp.md` and explain that the project predates the helper.

## This repository

Layout: `Blueprint.lean` (top level), `Blueprint/Chapters/*.lean`, generator `BlueprintMain.lean`,
notes in `Blueprint/README.md`. The blueprint covers `FormalGroupLaws/LubinTateTheory/`; the
paper ↔ Lean dictionary lives in `FormalGroupLaws/LubinTateTheory/README.md`. `lake build`
(default target `FormalGroupLaws`) does not build the blueprint.

Verso markup traps that have already cost a build here:

- Bold is `*bold*`, emphasis is `_emph_` — Markdown-style `**bold**` warns and renders wrong.
- A bare `_` outside code or math opens an emphasis span. In a `#doc` title this fails with
  `unexpected end of input`, which is why chapter titles avoid notation like `M_f(L)`.
- `:::group` descriptions are plain text: inline math there fails to convert. Keep them
  notation-free.
- Math is ``$`x` `` inline, ``$$`x` `` displayed (KaTeX).

Toolchain: the project pins `v4.30.0-rc2` to match its Mathlib revision, while the `v4.30.0`
branch of `verso-blueprint` declares `v4.30.0`. It builds, but `lake update` rewrites
`lean-toolchain` and invalidates the Mathlib cache. Afterwards run
`cp .lake/packages/mathlib/lean-toolchain ./lean-toolchain`, and check that `lake update` has not
moved `plausible` away from the revision Mathlib expects.
