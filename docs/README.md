# API and mathematical blueprint

From the repository root, with Git, Python 3.8+, Elan/Lake, a C toolchain, and LuaLaTeX
on your path, run

```sh
lake exe cache get docbuild/Catalog.lean
./scripts/docs build
./scripts/docs serve
```

Open <http://127.0.0.1:8000/>. The first build downloads the pinned toolchains and
dependencies and compiles both documentation tools. Subsequent builds reuse their Lake artifacts.
The Ubuntu packages for the PDF build are listed in the [workflow](../.github/workflows/docs.yml).

| Command | Result under `.lake/build/docs-site/` |
| --- | --- |
| `./scripts/docs build` | API, interactive blueprint, printable PDF, landing page |
| `./scripts/docs api` | `api/index.html` and the searchable module reference |
| `./scripts/docs blueprint` | `blueprint/index.html` and graph |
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

1. In [Catalog.lean](../docbuild/Catalog.lean), import the defining module and add the
   fully qualified name to the array. Lean checks the name, docstring, and defining module.
   The namespace may differ from the library name. Remove a name to withdraw the API entry.
2. Edit [the blueprint chapter](../docbuild/blueprint/PDEBlueprint/Blueprint.lean).
   Inside a theorem or definition block, use `{pdeStatement "Fully.qualified.name"}`.
   It reads the checked docstring, renders Markdown and LaTeX, and links to its API anchor.
   Add `:::proof` blocks for informal proofs and `{uses "label"}[]` for mathematical graph edges.
   Blueprint inclusion and reading order are independent of the order of the API catalog.
3. Run the complete build when changing visibility or chapter references. A withdrawn name
   that is still referenced by a chapter causes an elaboration error. Each API generation
   starts from a fresh database, so search and navigation track removals as well as additions.

## Toolchain boundary

**Library and API** use the repository's Lean pin. The CLI fetches doc-gen4 by commit into
`.lake/pde-docs/`, applies [the versioned patch](../docbuild/api/doc-gen4.patch), and
builds it against its own pinned Lake manifest. The patch ports the interproject-linking
changes from [the upstream development branch](https://github.com/kim-em/doc-gen4/commit/7ae50b8).
It also filters module members before indexing. The wrapper analyzes only catalog modules,
sets `DOCGEN_LOCAL_MODULE_ROOTS=PDEResearchLib`, and sets `DOCGEN_DEPS_DOCS_URL` to
Mathlib's hosted documentation. External constants in the selected types can link there.

**Blueprint** uses its own Elan pin and committed manifest in `docbuild/blueprint/`.
The catalog exporter runs in the library environment. It passes checked declaration data
across the toolchain boundary as text. The wrapper writes a git-ignored Lean data module,
then runs `lake exe vbp build` (with `--pdf` for a full build). The statement directive
uses Verso Blueprint's Markdown-to-Manual converter for both renderers. Graph edges are
authored in the chapter. Lean proof bodies and proof-completion metadata are not imported
across the two compiler versions.

On a library upgrade, select a matching doc-gen4 revision, refresh the patch, and rerun
the catalog checks. On a blueprint upgrade, update its toolchain, dependency revision, and
manifest together. Review an inline formula, display formula, citation, graph edge, and
API link in the output before merging.

## Publication

Pull requests build and check the site. The main-branch workflow uploads the same directory
as one GitHub Pages artifact. Select **Settings → Pages → Source → GitHub Actions** in
the repository to enable deployment. The root Lake library build remains independent of
the documentation packages.
