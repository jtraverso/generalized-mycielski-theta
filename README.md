# The Lovász theta number of generalized Mycielski graphs

**Juan Pablo Traverso Gianini · Preprint 1.0 · December 2, 2026**

Csonka and Simonyi asked whether the complementary Lovász theta number of a graph determines that of its generalized Mycielski graph at every height. This paper answers the question affirmatively. The same function transforms the vector chromatic number. A scalar recurrence computes the function using one step per layer after the first. [Csonka and Simonyi, §5, Question 2](https://doi.org/10.1109/TIT.2024.3394775)

## Read the paper / Leer el artículo

| Document / Documento | English | Español |
| --- | --- | --- |
| Manuscript | [PDF](preprints/MYCIELSKI/01_manuscript/mycielski_theta_en.pdf) · [Markdown](preprints/MYCIELSKI/01_manuscript/mycielski_theta_en.md) · [LaTeX](preprints/MYCIELSKI/01_manuscript/mycielski_theta_en.tex) | [PDF](preprints/MYCIELSKI/01_manuscript/mycielski_theta_es.pdf) · [Markdown](preprints/MYCIELSKI/01_manuscript/mycielski_theta_es.md) · [LaTeX](preprints/MYCIELSKI/01_manuscript/mycielski_theta_es.tex) |
| Formal companion | [PDF](preprints/MYCIELSKI/05_formalization/companion_en.pdf) · [Markdown](preprints/MYCIELSKI/05_formalization/companion_en.md) · [LaTeX](preprints/MYCIELSKI/05_formalization/companion_en.tex) | [PDF](preprints/MYCIELSKI/05_formalization/companion_es.pdf) · [Markdown](preprints/MYCIELSKI/05_formalization/companion_es.md) · [LaTeX](preprints/MYCIELSKI/05_formalization/companion_es.tex) |

[Complete edition / Edición completa](https://github.com/jtraverso/generalized-mycielski-theta/releases/download/v1.0/generalized-mycielski-theta-v1.0.zip) · [SHA-256](https://github.com/jtraverso/generalized-mycielski-theta/releases/download/v1.0/generalized-mycielski-theta-v1.0.zip.sha256)

## Formalization and reproducibility / Formalización y reproducibilidad

| Material | Contents |
| --- | --- |
| [Lean 4 source archive](preprints/MYCIELSKI/05_formalization/mycielski-theta-lean-v1.0.zip) | Pinned dependencies, instructions for rebuilding the proofs and the axiom report. The bilingual companion above maps the paper's results to Lean declarations. |
| [Computational checks](preprints/MYCIELSKI/03_reproducibility/README.md) | Exact rational certificates, full-graph and layer semidefinite programs, and comparisons with the scalar recurrence. |
| [Release audit](publication/AUDIT.md) | Checks on the bilingual editions, figures, certificates and proof archive. |

After extracting the complete edition, run `python3 scripts/verify_release.py` from its root to verify the files and archived evidence. To regenerate the TeX and PDFs from Markdown, run `python3 scripts/typeset.py` with Pandoc 3 and XeLaTeX. The [layout files](preprints/MYCIELSKI/03_reproducibility/layout) specify the fonts and page format.

## Palomar Registry / Registro Palomar

[Lean project prepared for Palomar, preprint 1.0](palomar/v1.0/README.md) · [Comparator and submission gates](palomar/v1.0/SUBMISSION.md). Registration is a separate process from the preprint release.

## Citation and licenses / Cita y licencias

Juan Pablo Traverso Gianini. *The Lovász theta number of generalized Mycielski graphs*. Preprint 1.0, 2026. Zenodo DOI (published 13 December 2026): [10.5281/zenodo.24749843](https://doi.org/10.5281/zenodo.24749843).

All contents of this repository, including the manuscripts, translations, companions, figures, documents, Lean code and Python scripts, are licensed under Apache-2.0. The published preprint editions on Zenodo are also available under CC-BY-4.0. [Citation metadata](CITATION.cff) · [Licenses](LEGAL_NOTICES.md) · [Attribution](NOTICE.md)
