# Formal companion to “The Lovász theta number of generalized Mycielski graphs”

**Juan Pablo Traverso Gianini**  
Independent researcher, Santiago, Chile  
[jtraverso@gmail.com](mailto:jtraverso@gmail.com) · [ORCID 0009-0003-6068-4096](https://orcid.org/0009-0003-6068-4096)

Formal companion · Preprint 1.0 · December 2, 2026  
DOI [10.5281/zenodo.24749843](https://doi.org/10.5281/zenodo.24749843)  
Publication repository: [https://github.com/jtraverso/generalized-mycielski-theta](https://github.com/jtraverso/generalized-mycielski-theta)

## Abstract

This companion identifies the Lean declarations used in the two transformation laws for generalized Mycielski graphs. It follows the proof from graph colorings to the two layer matrices, identifies the results for optimal colorings and their dependence on height, and gives the command for rebuilding the frozen sources.

## 1. The graph statements

Let $G$ be a finite nonempty simple graph, and let $r$ be a positive integer. In Lean, `generalizedGraph r G` has $r$ layers and an apex. The ordinary Mycielski construction has $r=2$. The expression `LovaszTheta.theta Gᶜ` denotes the Lovász theta number of the complement of $G$. The other parameter, `vectorChromatic G`, uses a weak inequality on edges. On graphs with an edge, `vectorChromatic_isLeast_vectors` in `WeakLift.lean` identifies it as the least value admitted by a unit-vector coloring. The edgeless value is one.

The two identities of Theorem 1.1 are `theta_eq_coneTransform` and `vectorChromatic_eq_coneTransform` in `WeakTransform.lean`. Each applies the same real function `coneTransform r` to its own input parameter. Thus equal base values give equal cone values, which answers Question 2 of Csonka and Simonyi for complementary theta. The real domain in the paper is $\{1\}\cup[2,\infty)$. At input one the cone value is two. At every real input $t\ge2$ the scalar maximum exists by `real_scalar_optimum` in `ScalarDomain.lean`.

## 2. From graph colorings to layer matrices

For a graph with an edge, put $b=1/(t-1)$, where $t$ is its base parameter. A strict coloring has adjacent inner products equal to minus its slope. A weak coloring bounds these inner products from above. The proof of the reverse implication in the two-block formula uses a different certificate for each convention.

- **Strict colorings.** `exists_theta_kernel` in `Duality.lean` obtains the positive semidefinite compression kernels from optimal primal and dual theta matrices. `GraphPair.toBlocks` in `ConeBlocks.lean` compresses a cone coloring to matrices indexed by the layers and the apex. The second matrix has zero apex row and column. The certificate for the greatest feasible positive slope is `cone_sdp_optimum` in `SDPOptimum.lean`.
- **Weak colorings.** `exists_weak_kernel` in `WeakDualKernel.lean` yields weights whose edge terms have the sign required to sum inequalities. `WeakGraphPair.toScalar` in `WeakCompression.lean` extracts scalar amplitudes from a weak coloring. The return to graph colorings uses nonnegative coefficients on the base edge products. This is where the formal proof uses the direction of the weak inequality.

The scalar and matrix constraints at a trial slope are related by `scalarPath_iff_blocks` in `ScalarBlocks.lean`. For $0\le s\le b$, `scalar_path_iff_greedy` in `AngleIteration.lean` decides scalar feasibility by $r-1$ applications of the largest feasible one-step amplitude followed by a comparison with $s$.

## 3. Optimal colorings and exact values

The assertion that both blocks can have rank one at the same optimum is `exists_rank_one_optimum` in `OptimalRank.lean`. The optimal recurrence is `exists_optimal_recurrence` in `LayerRecurrence.lean`. Given an optimal coloring of a base graph with an edge in $d$ coordinates, `optimal_color_add_coordinate` in `AngleOptimal.lean` and `weak_optimal_add_coordinate` in `TransformRates.lean` produce a coloring of its cone at the optimal strict or weak slope in $d+1$ coordinates.

At height three, `existsUnique_admissible_sextic` in `GeneralUnique.lean` proves uniqueness on the stated interval. The polynomial and radical equations agree there. The identification with the transform for each real $k=t-1\ge1$ is `coneTransform_three_of_root` in `RealThree.lean`. For input three, `theta_three_at_three` in `InputThree.lean` gives the two exact rational endpoints in (4.5).

At input two, `coneTransform_at_two` and `coneTransform_at_two_asymptotic` in `TransformRates.lean` give the odd-cycle formula and its leading asymptotic term. For each fixed $t>2$, `coneTransform_exponential_rate` in `ExponentialTransform.lean` gives explicit positive upper and lower multiples of $(t-1+\sqrt{t(t-2)})^{-2r}$. Section 5.1 asks about varying inputs $t=2+\lambda/r^2$ for fixed $\lambda>0$. This limit remains open in the manuscript.

## 4. Reproducing the verification

The author’s Palomar formalizations of the ordinary Mycielski graph and the Lovász bound for the pentagon are the starting points for the comparison in this paper. [Mycielski entry](https://palomar-registry.org/entry.html?id=PALOMAR-2026-10-17-000009&version=2) · [Pentagon entry](https://palomar-registry.org/entry.html?id=PALOMAR-2026-10-21-000003&version=1)

The definition `generalizedGraph` is local to `Lift.lean`. For complementary theta the project imports `LovaszTheta.Duality` from Jinshan Mu’s library. The proofs use the declarations `exists_dual_certificate`, `exists_theta_maximizer`, and `theta_le_of_majorant`. The library is pinned at the revision used in the build. [LovaszTheta](https://github.com/jinshanmu/LovaszTheta/tree/37019ecfa2c34ce22c8a9fe9f54e97efb01c71df)

The proofs were frozen at commit `e0371067f9fd1c2ccc9857934827372a53e51190`. Their code is identical in the compiled and audited revision `8a781faccbf49f186f996f22ce3df9a9ab4b7ab3`. The latter adds a direct query for the exact formula at input two to `Audit.lean`, bringing the audit to 76 declarations. The project uses Lean 4.36.0, Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, and Jinshan Mu’s LovaszTheta project at `37019ecfa2c34ce22c8a9fe9f54e97efb01c71df`.

Extract `mycielski-theta-lean-v1.0.zip` and open the directory containing `reproduce.py`. The full check requires Python 3.11 or later, Git, Elan, and network access on the first build. Run the following command.

```bash
python3 reproduce.py
```

The helper checks the recorded source and all ten dependency revisions, builds the upstream duality target and the 48 local library targets, and runs the 76 axiom queries. The recorded audit found only the standard Lean axioms `propext`, `Classical.choice`, and `Quot.sound` among the dependencies of these declarations. The archive includes the checked output in `validation/checking-axioms.log`. To check the source inventory and revision pins without running Lean, use `python3 reproduce.py --source-only`.
