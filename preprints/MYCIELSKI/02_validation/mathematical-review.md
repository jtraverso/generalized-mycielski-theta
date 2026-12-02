# Mathematical review of Preprint 1.0

The paper answers Question 2 of Csonka and Simonyi for the complementary Lovász theta number at every positive height. Theorem 1.1 also identifies the action on the weak vector chromatic number. The input in each identity is the base value in the same convention. The theorem quantifies over finite simple graphs with at least one vertex.

| Passage | Reviewed detail |
| --- | --- |
| §1 | Height two is the ordinary Mycielski construction. Cubitt et al. explain the motivation for comparing layers. The proof of Theorem 1.1 proceeds through the two-block equivalence and scalar monotonicity in §§2–3. |
| §§2.1–2.3 | The graph correspondence uses positive slopes. In the strict convention the normalized edge weights can have either sign. In the weak convention complementary slackness gives nonnegative weights. Compression preserves positive semidefiniteness by the Gram argument. The dual in Godsil et al. maximizes and the primal minimizes. |
| §§2.4–2.5 | Lemma 2.2 constructs exact Gram matrices before it is used in repairing a weak solution. The weak coloring formula precedes the example. For its first assignment the largest weak slope is 2/5. The second row adjusts the amplitudes at the prescribed slope 47/169. The proof also accounts for a nonempty edgeless base. |
| §3 | Lemma 3.1 supplies attainment of the scalar supremum. By Lemma 2.2 it equals the maximum of (2.1). The rightmost point of the feasible arc gives the one-step test. Saturation at the optimum yields two rank-one blocks and an optimal lift in one additional coordinate. Both endpoints in Figure 1 and its largest abscissa have exact rational checks. |
| §4 | The proof selects the admissible interval before squaring. Exact substitution gives the sextic. At input three, the floor quotients from integer Horner evaluation are 181 and −31. A Sturm count and three portable polynomial certificates independently check the isolated root. |
| §5 | The endpoint formula is proved at input two. The quantities involving 1/(q−1) are introduced only for t>2. Applying the endpoint result to the single edge recovers the odd-cycle value. The scaling question in §5.1 is open. |
| Appendix A | The graph identities, continuous input range, optimal lifts, admissible height-three root and both height laws are mapped to Lean declarations in the companion. The compiled audit includes the exact endpoint declaration. |

The [bibliographic review](references.md) gives the sources for the cited formulations. The [numerical reproduction guide](../03_reproducibility/README.md) explains which checks are exact and which compare floating-point solutions. The [Lean build record](lean/build.json) identifies the executed commands and upstream revisions.
