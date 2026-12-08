# Palomar submission manifest — preprint 1.0

- Repository: `jtraverso/generalized-mycielski-theta` (public GitHub repository)
- Project path: `palomar/v1.0`
- Comparator configuration: `palomar/v1.0/comparator.json`
- Formalization metadata: `palomar/v1.0/formalization.yaml`
- Responsible author/maintainer: Juan Pablo Traverso Gianini
- Origin: the author's published preprint 1.0, [Zenodo DOI 10.5281/zenodo.24749843](https://doi.org/10.5281/zenodo.24749843).
- Registry target: new Palomar ID (no prior registration of this new all-height result).
- Exactly two theorems are selected in Comparator: order preservation and equality preservation for complementary theta at positive heights.
- Source size: 51 regular Lean files; each begins with `module`. `Challenge.lean` is independent from the local proof modules and external `LovaszTheta` definitions.
- Dependencies are fixed by `lake-manifest.json`, `lakefile.toml` and `lean-toolchain`; the root `LICENSE` applies.

## Gates

1. **Structural source preparation:** complete on this Git revision; module headers and import visibility were ported. A subsequent kernel compilation is required to validate the port.
2. **Official Palomar full preflight:** not yet PASS; see [the project's Actions preflight](https://github.com/jtraverso/generalized-mycielski-theta/actions/workflows/palomar-mycielski.yml). The older preflight on `palomar/v1.0` was cancelled, **not successful**.
3. **Registration intake:** not started. Palomar's ordinary submission requires the public full 40-character commit SHA, successful full preflight, and a responsible author/maintainer authentication. The browser OAuth step must be completed by that person; an agent may not impersonate it.
4. **Registration decision:** after Palomar mechanical verification and editorial review, the author must review and explicitly authorize final registration. A preflight run or a submitted intake does not alone assign a public Palomar ID.

The source preprint and the registry package are distinct: publishing or modifying the latter does not rewrite the frozen preprint 1.0 or its release assets.

Packaging note (2026-12-08): Palomar preflight requires exactly one conventional root licence file. `LICENSE` remains the Apache-2.0 legal licence; the explanatory CC BY / Apache allocation has been preserved as [`LEGAL_NOTICES.md`](../../LEGAL_NOTICES.md). The initial preflight failed on this filename conflict before Lean was compiled; a fresh full run is required.
