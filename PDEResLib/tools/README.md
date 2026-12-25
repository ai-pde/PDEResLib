# PDEResLib tools

**Historical (since 2026-11-20).** PDEResLib is now the canonical source and is edited directly.
These files record how it was originally built from the originals. Do not rerun `apply` or `add`
over the current tree: that would overwrite direct edits with copies of the originals.

These files define how PDEResLib is built from the originals: the research folders, the top-level
`Toolkit/`, and the `PDE/` modules those need. Every copy differs from its original only in its
`import` lines. The layout is decided by the rules below.

| File | Role |
|---|---|
| `make_reslib.py` | the copy script; `dry` writes the plan, `apply` builds a fresh tree, `add` adds missing files |
| `moves.json` | per-module moves of the reclassification of the former `Toolkit/Foundations/` |
| `rules.json` | prefix rules of the flattening, e.g. `Foundations/Equations/Laplace/` → `PDE/ClassicalPDE/Elliptic/Laplace/` |
| `post_rules.json` | second layer of prefix rules: the `HarmonicAnalysis` and `Calculus` subfolders |

A file's destination is computed in this order:
1. folder mapping of `PDE/` (`PDE_MAP` in the script);
2. `moves.json`;
3. the first matching rule in `rules.json`;
4. the first matching rule in `post_rules.json`.

## Usage

Run from the repository root:

```
python3 PDEResLib/tools/make_reslib.py dry     # writes $TMPDIR/pdereslib-plan/plan.tsv
```

To check that the current tree matches the rules, compare the plan with the files on disk. Every
planned destination should exist, and no `.lean` file outside the plan should exist (apart from
`tools/` and the top-level `README.md`).

To change the layout:
1. add a rule to the relevant JSON file;
2. move the files and rewrite the import lines that point to them;
3. rerun `dry` to confirm the plan matches the files on disk;
4. `lake build PDEResLib`.

When an original changes, re-render its copy: map each import line through the same mapping.
The script's `render` logic does this.
