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

The checked `main.pdf` has SHA-256 `c947109b12d303c48f8a8b0a27693afa24d89081d374fb7f752d6f626c0a1bc2`.

## Source layout

- [main.tex](main.tex) sets the manuscript structure and typography.
- [sections/](sections/) contains the definitions, proofs, and formalization notes.
- [figures/](figures/) contains the five vector figures compiled with TikZ.
- [references.bib](references.bib) is the bibliography processed by BibTeX during the Tectonic build.

## Citation and license

For the title and repository URL to cite, see the [project citation](../README.md#citation). The manuscript, LaTeX sources, TikZ figures, bibliography file, and documentation are licensed under [CC BY 4.0](../LICENSES/CC-BY-4.0.txt). See the [license scope and third-party notices](../LICENSE.md).
