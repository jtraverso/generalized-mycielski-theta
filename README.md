# The Lovász theta number of generalized Mycielski graphs

**Juan Pablo Traverso Gianini · Preprint 1.0 · Private release candidate · December 2, 2026**

For every height, the complementary Lovász theta number of a generalized Mycielski graph is determined by the corresponding value of its base graph. The same transformation acts on the ordinary vector chromatic number. A semidefinite program with one index per layer and a scalar recurrence compute the transformation.

| | English | Español |
| --- | --- | --- |
| Manuscript | [PDF](preprints/MYCIELSKI/01_manuscript/mycielski_theta_en.pdf) · [Markdown](preprints/MYCIELSKI/01_manuscript/mycielski_theta_en.md) · [LaTeX](preprints/MYCIELSKI/01_manuscript/mycielski_theta_en.tex) | [PDF](preprints/MYCIELSKI/01_manuscript/mycielski_theta_es.pdf) · [Markdown](preprints/MYCIELSKI/01_manuscript/mycielski_theta_es.md) · [LaTeX](preprints/MYCIELSKI/01_manuscript/mycielski_theta_es.tex) |
| Formal companion | [PDF](preprints/MYCIELSKI/05_formalization/companion_en.pdf) · [Markdown](preprints/MYCIELSKI/05_formalization/companion_en.md) · [LaTeX](preprints/MYCIELSKI/05_formalization/companion_en.tex) | [PDF](preprints/MYCIELSKI/05_formalization/companion_es.pdf) · [Markdown](preprints/MYCIELSKI/05_formalization/companion_es.md) · [LaTeX](preprints/MYCIELSKI/05_formalization/companion_es.tex) |

The [audit report](publication/AUDIT.md) identifies the mathematical and editorial checks and their evidence. The [Lean source archive](preprints/MYCIELSKI/05_formalization/mycielski-theta-lean-v1.0.zip) includes the build instructions, dependency pins, and axiom log. The [computational checks](preprints/MYCIELSKI/03_reproducibility/README.md) include the exact rational certificates and the code for reproducing the full-graph and layer computations.

From this directory, run `python3 scripts/verify_release.py` to verify file integrity and the saved audit evidence. To regenerate the four PDFs and their LaTeX sources from Markdown, run `python3 scripts/typeset.py` with Pandoc 3, XeLaTeX and the font and package dependencies listed in the renderer. Markdown is the canonical source of each edition. The renderer uses the [English](preprints/MYCIELSKI/03_reproducibility/layout/series_en.tex) and [Spanish](preprints/MYCIELSKI/03_reproducibility/layout/series_es.tex) templates published with INTEGRAL and STEINER-PROFILES (A4, 11 point, Latin Modern). The generated LaTeX files also compile directly with XeLaTeX from their own directories. The figure is supplied as SVG for Markdown and vector PDF for LaTeX. To redraw it, run `python3 scripts/draw_figure.py --language en` and repeat with `--language es` (Matplotlib and NumPy).

Official publication repository: [https://github.com/jtraverso/generalized-mycielski-theta](https://github.com/jtraverso/generalized-mycielski-theta). This private repository contains the current 1.0 edition for final author review. Zenodo has reserved [10.5281/zenodo.24749843](https://doi.org/10.5281/zenodo.24749843) for this edition. The official deposit and release date will be recorded upon publication. [Citation metadata](CITATION.cff) · [Licenses](LICENSE.md) · [Attribution](NOTICE.md)
