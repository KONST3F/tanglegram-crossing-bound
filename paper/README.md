# Manuscript and LaTeX sources

[Read the English manuscript](main.pdf) · [Paper-to-Lean concordance](LEAN-CORRESPONDENCE.md) · [Lean project guide](../lean/README.md)

## Build the PDF

From this directory, run `tectonic main.tex`. The checked build uses Tectonic version `0.17.0+20260731` and its standard v33 bundle. The first run may need to download the LaTeX files it uses. With the bundle files already cached, `tectonic --only-cached main.tex` is sufficient.

For a byte-for-byte rebuild, use the same Tectonic version and set the build timestamp. In a POSIX shell, run

```sh
SOURCE_DATE_EPOCH=1796256000 tectonic main.tex
```

In PowerShell, run

```powershell
$env:SOURCE_DATE_EPOCH = '1796256000'
tectonic main.tex
```

The checked `main.pdf` has SHA-256 `3b91b8519eee76eb1d85c5f210b6ee5a78cd749267f9af46b1e0b578870adf19`.

## Source layout

- [main.tex](main.tex) sets the manuscript structure and typography.
- [sections/](sections/) contains the definitions, proofs, and formalization notes.
- [figures/](figures/) contains the five vector figures compiled with TikZ.
- [references.bib](references.bib) is the bibliography processed by BibTeX during the Tectonic build.
