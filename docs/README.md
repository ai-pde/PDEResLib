# API and mathematical blueprint

From the repository root, with Git, Python 3.8+, Elan/Lake, a C toolchain, and LuaLaTeX
on your path, run

```sh
lake exe cache get docbuild/Catalog.lean
./scripts/docs build
./scripts/docs serve
```

Open <http://127.0.0.1:8000/>. The first build downloads the pinned toolchain and
dependencies and compiles both documentation tools. Subsequent builds reuse their Lake artifacts.
The Ubuntu packages for the PDF build are listed in the [workflow](../.github/workflows/docs.yml).

| Command | Result under `.lake/build/docs-site/` |
| --- | --- |
| `./scripts/docs build` | API, interactive blueprint, printable PDF, landing page |
| `./scripts/docs api` | `api/index.html` and the searchable module reference |
| `./scripts/docs blueprint` | `blueprint/index.html` with expandable topics |
| `./scripts/docs pdf` | Updated HTML blueprint and `blueprint.pdf` |
| `./scripts/docs check` | Cross-check the complete built site against the current catalog |
| `./scripts/docs serve --port 8080` | Local HTTP preview on port 8080 |

## Author a statement

Use `/-- … -/` above a declaration, backticks for Lean names, `$…$` for inline TeX,
and `$$…$$` for displayed estimates. Write backslashes once. Give the hypotheses and
the dependence of constants in the statement. Keep proof ideas in the blueprint chapter.
A `/-! … -/` module overview is useful to source readers. The curated reference publishes
declaration comments. [Mathlib documentation style](https://mathlib.org/contribute/doc.html)

Add papers to [references.bib](references.bib). Write `[DeGiorgi1957]` or
`[De Giorgi, Theorem 1][DeGiorgi1957]` in a docstring. Doc-gen4 formats the BibTeX entries,
and the blueprint uses the same keys and formatted bibliography. Include a DOI or an
arXiv abstract URL when available.

## Choose API entries and tell the mathematical story

1. The public API includes public declarations scoring **50 or higher** in the declaration survey
   (snapshot `4de4429`; entries for files removed in the v4.37 port were dropped or
   replaced by the original declaration they copied). The checked-in catalog freezes that selection. When refreshing
   the scores, synchronize its imports and names with the qualifying public rows.
   In [Catalog.lean](../docbuild/Catalog.lean), import the defining module and add the
   fully qualified name to the array. Lean checks the name, docstring, and defining module.
   The namespace may differ from the library name. Remove a name to withdraw the API entry.
2. Edit [Topics.json](../docbuild/blueprint/PDEBlueprint/Topics.json) to change the blueprint.
   Its nested arrays define topic order and parentage. Each topic has a display label,
   a mathematical description, and optional `children` and `declarations` arrays.
   A declaration name inserts its checked docstring and API link inside the topic.
   Topic paths distinguish repeated labels. The HTML reader can expand each topic,
   and the PDF prints the complete tree with the topic paths as headings.
   The native Dependency Graph represents each topic as a Blueprint definition.
   Its statement-dependency edges record topic parentage, and its node previews contain
   the topic descriptions and selected declarations.
   To preview both formats locally, run `./scripts/docs pdf`.
3. Run the complete build when changing visibility or chapter references. A withdrawn name
   that is still referenced by a chapter causes an elaboration error. Each API generation
   starts from a fresh database, so search and navigation track removals as well as additions.

## Toolchain

**Library and API** use the repository's Lean pin. The CLI fetches doc-gen4 by commit into
`.lake/pde-docs/`, applies [the versioned patch](../docbuild/api/doc-gen4.patch), and
builds it against its own pinned Lake manifest. The patch ports the interproject-linking
changes from [the upstream development branch](https://github.com/kim-em/doc-gen4/commit/7ae50b8).
It also filters module members before indexing. The wrapper analyzes only catalog modules,
sets `DOCGEN_LOCAL_MODULE_ROOTS=PDEResLib`, and sets `DOCGEN_DEPS_DOCS_URL` to
Mathlib's hosted documentation. External constants in the selected types can link there.

**Blueprint** also builds with the repository's Lean `v4.37.1`. Its separate Lake project
pins a commit on Verso Blueprint's 4.37 maintenance line, which selects matching versions of
Verso, Verso Slides, and ProofWidgets. Keep the blueprint and library toolchain files in sync. Use
`lake --keep-toolchain update` in `docbuild/blueprint` when intentionally refreshing its lockfile.

The catalog exporter passes checked statements and references as text to the blueprint job.
The wrapper writes a git-ignored Lean data module. The chapter directives use Verso's
Markdown parser with LaTeX math enabled. The renderer builds HTML and PDF with
`lake exe vbp build --pdf`.

On a Lean upgrade, update both toolchain files, both documentation tools, and their dependencies
together, refresh the doc-gen4 patch, and rerun the catalog checks. Review an inline formula, display formula, citation, topic nesting, and
API link in the output before merging.

## Publication

The Documentation workflow uses two fresh runners. The API job exports the generated API,
checked catalog, and bibliography as the `docs-input` artifact. The blueprint job consumes
that artifact from the same run, renders HTML and PDF, and checks the assembled site.
Pull requests build and check the site. The main-branch workflow uploads the same directory
as one GitHub Pages artifact. Select **Settings → Pages → Source → GitHub Actions** in
the repository to enable deployment. The root Lake library build remains independent of
the documentation packages.
