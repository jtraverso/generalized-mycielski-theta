# Independent SDP and certificate checks

The benchmark covers both vector-coloring conventions on six graphs and their cones of heights 1–4. The 60 rows include 12 base controls. The inputs are the edgeless graph on three vertices, the complete graphs $K_2,K_3,K_4$, the cycle $C_5$, and the circulant on $\mathbb Z/16$ joining vertices at cyclic distances $1,2,3,6,8$. All calculations run locally. Height zero in the CSV labels the original graph.

## Results

| Check | Result |
| --- | --- |
| Full graph SDP vs. the scalar formula, 48 cones | Largest absolute difference $2.22\times10^{-6}$ |
| Two-block SDP vs. the scalar formula, 40 cones with base input at least 2 | Largest absolute difference $3.65\times10^{-9}$ |
| Multiprecision height stress test | 200 interior estimates and 40 endpoint evaluations over heights 1–40, plus six comparisons to the published height-two formula. See `results/height.csv` and `results/height_summary.json`. |
| 60 exact rational primal/dual enclosures | Both matrices passed Certo's exact inertia test in every row. The widest enclosure has width $1.07\times10^{-5}$, rounded upward. |
| 44 portable Certo certificates | The CLI generated and independently replayed both matrix certificates for each $K_2$ and $K_3$ row and each circulant base row. |
| Strict and weak inputs on the circulant | Strict input lies in $(4.53163580,4.53163599)$, weak input in $(4.50792995,4.50793016)$. The two certified intervals remain disjoint at each height from 1 through 4. |
| 3 portable polynomial certificates | Certo bounds the K3 output polynomial by a positive margin below the lower endpoint and a negative margin above the upper endpoint, and bounds its derivative above by $-1$ throughout $[3,13/4]$. |
| Complete-graph height-three example | Exact polynomial arithmetic isolates one output root between 3.0047352591985448115 and 3.0047352591985448116, with endpoint signs $+$ and $-$. |

The full PSD program computes the parameter on the actual vertices. For $M_4(\mathrm{Circ16})$ this gives a 65-by-65 matrix. The layer program uses PSD blocks of orders $r+1$ and $r$. The scalar calculation uses 70-digit arithmetic and 180 bisections on the slope. It takes the exact midpoint of the certified base interval, converted to binary64 before the scalar calculation, as its numerical input. For $t=1$ it uses the value 2 directly. Each convention receives its own input. The two numerical differences in the table are comparisons of computed values. The rational bounds on the full graph optimum are verified separately.

`results/comparison.csv` lists graph orders, sizes, solvers, estimates, and both endpoints of every rational enclosure. Fractions in the `lower` and `upper` columns are authoritative. The neighboring decimal columns are rounded. A few floating full-SDP estimates on the complete graphs differ slightly from their exact integer values. The `results/witnesses` directory supplies every integer matrix used for enclosure, including the large examples. The `results/certo` directory contains the 44 portable matrix CLI certificates. Both sets are gzip-compressed JSON.

## Reproduce

The recorded run used CPython 3.12.16. From this directory create and activate an environment, install the dependencies, then run the verifier.

```sh
python3.12 -m venv .venv
. .venv/bin/activate
python -m pip install -r requirements.txt
python verify_checks.py
python check_algebra.py
```

The verifier reads the stored matrices, reconstructs adjacency using an independent vertex-index rule, checks every rational side condition, runs the exact matrix-inertia algorithm, and invokes the local `certo verify` command. It also uses exact polynomial arithmetic to test the stated $M_3(K_3)$ interval and uses Chebyshev root counts to check that all eight $K_2$ cone enclosures contain $1+\sec(\pi/(2r+1))$. Its output should agree with `results/verification.json`.

The algebra script produces `results/algebra.json` and replays the three polynomial certificates under `results/certo_algebra`. It checks both Horner quotients and remainders, the height-three polynomial factorization, the rational substitution and squared residual of (4.4), the displayed three-layer amplitudes, both rows of the clipping example (including all 18 edges of both concrete colorings), Figure 1, and identity (5.1).

To repeat the optimization and construct fresh witnesses and certificates in a separate directory, run

```sh
python check_sdp.py --output rerun
python verify_checks.py --results rerun --make-certs
python check_algebra.py --results rerun --make-certs
```

A separate numerical test of the height law uses 220 decimal places. Run `python check_height.py --results rerun` to regenerate its table. It evaluates the slope using the one-step decision test and brackets the small deficit directly. The height bounds play no role in choosing the bracket. The program compares the increment at every height $1,\dots,40$ with both bounds at $t=2.001,2.1,3,5,20$, and with the odd-cycle formula at $t=2$. At height two it also checks the closed formula of [Csonka and Simonyi, Theorem 2](https://arxiv.org/abs/2312.09224) on all six inputs. These multiprecision comparisons are numerical.

Solver versions and hardware may affect the rounded witnesses. The exact verifier checks the regenerated witnesses in their own right. Replaying the supplied certificates requires only Certo and SymPy in the active environment. The Python executable and `certo` CLI must be from the same environment.

## What the exact checks establish

Let $P,Z$ be the two integer matrices supplied for a row, and let $a$ be its positive integer scale. The verifier checks symmetry and positive semidefiniteness of each. It reconstructs the graph without referring to the edge-list constructor used by the solver script. It checks $\operatorname{tr}P>0$, zeros off the diagonal on nonedges in $P$, and a common diagonal in $Z$. On edges it checks $Z_{uv}=-a$ in the strict convention. In the weak convention it checks $P_{uv}\ge0$ and $Z_{uv}\le-a$. Therefore $P/\operatorname{tr}P$ and $Z/a$ are feasible in the graph primal and dual programs, giving the exact enclosure
$$
 \frac{\sum_{u,v}P_{uv}}{\operatorname{tr}P}
 \ \le p(G)\le\ 1+\frac{Z_{00}}{a}.
$$
For complete graphs the matrices are $J,nI-J$, and both endpoints equal $n$. For other graphs numerical rounding and a diagonal shift supply candidate matrices. Their validity follows from the subsequent exact checks.

The matrix checks use Juan Pablo Traverso's Certo. Its `certo.inertia.signature` checks all 120 matrices exactly by fraction-free rational congruences. For 44 of these matrices the `certo matrix --safe` CLI also records congruence transformations in portable certificates, and `certo verify` replays them. The verifier checks the embedded matrix and digest against the source it reconstructs. CVXPY with Clarabel or SCS supplies the floating optimization estimates. The paper's Lean proofs cover the general theorems. [Certo source](https://github.com/jtraverso/certo-math) · [Certo 0.40.0](https://pypi.org/project/certo-math/0.40.0/)
