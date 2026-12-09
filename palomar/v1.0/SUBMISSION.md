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

Packaging note (2026-12-08): Palomar preflight requires exactly one conventional root licence file. `LICENSE` is the Apache-2.0 legal licence. As of 2026-12-09, all repository contents, including manuscripts and companions, are licensed under Apache-2.0; see [`LEGAL_NOTICES.md`](../../LEGAL_NOTICES.md). The initial preflight failed on this filename conflict before Lean was compiled; a fresh full run is required.

## Follow-up preflight (2026-12-08)

- Run [48032869501](https://github.com/jtraverso/generalized-mycielski-theta/actions/runs/48032869501) on `0ad37dabf8e8e318d6117d154a2391ad5acf14c2`: preparation passed (`ready=true`); the Solution build failed. The mechanical report identifies two independent blockers: invalid Lean 4.36 `public import all Lift` syntax in `Coloring.lean`, and a read-only `.lake/packages/lovasz_theta/Lean/.lake` build path for `LovaszTheta.Theta`.
- This revision separates `public import X` and `import all X` in all affected project modules, as instructed by Lean's diagnostic. The theorem statements, proof bodies, Challenge, Comparator configuration, and dependency pins are unchanged. A fresh full preflight is required; the import repair is not yet kernel-verified.
- The nested dependency remains pinned to the original upstream commit. The sandbox failure is not bypassed, and no unlicensed upstream source is copied. If the next run reproduces the read-only error, report the nested-dependency build-path problem to Palomar maintainers or use an explicitly licensed, supported dependency layout with documented provenance.
- Registry submission and registration remain pending; a public reusable-workflow run is advisory, not a registry entry.

## Candidate independent SDP integration (2026-12-08)

The final preflight on the historical dependency (run [48037392934](https://github.com/jtraverso/generalized-mycielski-theta/actions/runs/48037392934)) reports only the read-only dependency build failure, with no Lean error excerpts. This branch replaces the nested external package with the author's root-level Apache-2.0 package at `a5cacd79836e585003ecd54e814c4436cb5282cf`. All 17 modules with qualified references or direct imports are adapted to ThetaSDP. Challenge.lean, Solution.lean, comparator.json and the preprint/release remain byte-identical. The new dependency's full audit and this branch's Palomar preflight are pending; do not merge or submit until both pass. Historical attribution is preserved.

## Library-only distribution checkpoint

Preflight [48040518660](https://github.com/jtraverso/generalized-mycielski-theta/actions/runs/48040518660) refused the Challenge module because the dependency's historical root contained Challenge.lean (and Solution.lean). The new dependency pin `a5cacd79836e585003ecd54e814c4436cb5282cf` on branch sdp-library-v4.36 contains only the reusable ThetaSDP package, with an identical Lean source tree (Git tree `d14fdc81d1cd664491b4c379a953800599b45b2a`) to the certified commit `4c1348ac923434e5f783338a85e6f704577c8b0e`. The old repository main and historical submissions are preserved. The new package's CI and the new official preflight must pass. No proof code, theorem statement, Challenge, Solution, Comparator or frozen preprint was changed by this packaging correction.

## Comparator acceptance and full-source audit

The official mechanical report for `809bc778716af2c49ce57106bb49d45fa1fd94bb` ([run 48044140486](https://github.com/jtraverso/generalized-mycielski-theta/actions/runs/48044140486), [report](https://github.com/jtraverso/generalized-mycielski-theta/actions/runs/48044140486/artifacts/16159608772)) reports PASS, with no errors or warnings: both compared statements accepted, con-ron accepted 38,029 declarations, and NanoDa accepted. The subsequent expanded build of all 76 audited results exposed an unrelated module-visibility issue in ScalarBlocks.lean (private computational helper vecs used inside the exposed definition ScalarConePath.toBlocks). The correction places its computational helpers and their lemmas in a public, explicitly scoped ScalarBlocksAux namespace. The compared theorem statements, Challenge, Solution, and immutable dependency pin are unchanged. Full-source build/axiom audit and exact revised-source preflight remain pending.
