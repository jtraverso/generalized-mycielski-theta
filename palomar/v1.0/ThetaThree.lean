module

public import GeneralUnique
import all GeneralUnique
public import Duality
import all Duality
public import ConeBlocks
import all ConeBlocks
public import Attainment
import all Attainment
public import EdgeBound
import all EdgeBound

@[expose] public section

noncomputable section
namespace MycielskiTheta
open GeneralizedMycielski.ThreeLayerPolynomial

/-- Extract the three-layer inequalities by specializing the all-height path. -/
def GraphPair.feasibleThree {V D : Type*} [Fintype V] [Fintype D] [DecidableEq V]
    {G : SimpleGraph V} {b : ℝ} (w : GraphPair G b) (hb : 0 ≤ b) (s : ℝ)
    (c : ConeVertex 3 V → D → ℝ)
    (hu : ∀ u, coordDot (c u) (c u) = 1)
    (he : ∀ u v, (generalizedGraph 3 G).Adj u v → coordDot (c u) (c v) = -s) :
    FeasibleThree b s := by
  let p := (w.toBlocks 3 s c hu he).toScalar (by decide) hb
  refine ⟨p.x 0, p.x 1, p.x 2, p.a 0, p.a 1, p.a 2,
    p.xpos 0 (by decide), p.xpos 1 (by decide), p.xpos 2 (by decide),
    p.apos 0 (by decide), p.apos 1 (by decide), p.apos 2 (by decide),
    p.unit 0 (by decide), p.unit 1 (by decide), p.unit 2 (by decide),
    p.base.le, p.step 0 (by decide), p.step 1 (by decide), ?_⟩
  have h := p.step 2 (by decide)
  change s ≤ p.x 2 * p.x 3 + b * p.a 2 * p.a 3 at h
  simpa only [p.apex_x, p.apex_a, mul_one, mul_zero, add_zero] using h

/-- The root on the positive admissible branch equals the actual change in
the standard trace-one Lovász theta number of the complement. -/
theorem theta_three_eq_of_root {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) {k h : ℝ} (hk : 1 ≤ k)
    (ht : LovaszTheta.theta Gᶜ = k+1)
    (hh : 0 < h) (adm : 2*k*h + h^2 < 1) (hr : radicalEquation k h) :
    LovaszTheta.theta (generalizedGraph 3 G)ᶜ = k+1+h := by
  classical
  let H := generalizedGraph 3 G
  let K := LovaszTheta.theta Hᶜ - 1
  have hK : LovaszTheta.theta Hᶜ = K + 1 := by dsimp [K]; ring
  have hK1 : (1:ℝ) ≤ K := by
    have := two_le_theta_compl_cone G (show 0 < 3 by decide)
    dsimp [K,H]; linarith
  have hk0 : 0 < k := by linarith
  have hK0 : 0 < K := by linarith
  have hkh : 0 < k+h := by linarith
  let p := threeLayerSaturated hk hh adm hr
  let amp := p.signedAmplitudes
  obtain ⟨c,cu,ce⟩ := theta_strict_vectors G k hk0 ht
  have hUpper : LovaszTheta.theta Hᶜ ≤ k+1+h := by
    have tx := theta_le_of_strict_vectors H (1/(k+h)) (by positivity)
      (amp.extend c) (amp.unit_lift c cu)
      (fun _ _ e => amp.strict_edge_lift c ce e)
    simpa [one_div, add_assoc, add_comm, add_left_comm] using tx
  obtain ⟨d,du,de⟩ := theta_strict_vectors H K hK0 hK
  obtain ⟨gpair⟩ := exists_theta_kernel G k hk0 ht
  let f := gpair.feasibleThree (by positivity) (1/K) d du de
  have hsb : 1/(k+h) < 1/k := by
    apply (div_lt_div_iff₀ hkh hk0).2; linarith
  have hsmall : 1/k ≤ 1 := (div_le_one hk0).2 hk
  have hval := p.bounds_feasible f (by positivity) hsmall (by positivity) hsb
  have hrev : k+h ≤ K := by
    have := (div_le_div_iff₀ hK0 hkh).1 hval
    linarith
  exact le_antisymm hUpper (by linarith)

/-- Graph-level sextic law, including existence and uniqueness on the branch.
Both theta occurrences use the ordinary primal SDP on the complemented graph. -/
theorem theta_three_increment {V : Type*} [Fintype V] (G : SimpleGraph V)
    {a b : V} (edge : G.Adj a b) :
    let k := LovaszTheta.theta Gᶜ - 1
    ∃! h : ℝ, (0 < h ∧ h < Real.sqrt (k^2+1)-k ∧ polynomial k h = 0) ∧
      LovaszTheta.theta (generalizedGraph 3 G)ᶜ = LovaszTheta.theta Gᶜ + h := by
  classical
  letI : Nonempty V := ⟨a⟩
  dsimp only
  let k := LovaszTheta.theta Gᶜ - 1
  have ht : LovaszTheta.theta Gᶜ = k+1 := by dsimp [k]; ring
  have hk : 1 ≤ k := by have := two_le_theta_compl_of_edge G edge; dsimp [k]; linarith
  obtain ⟨h,hs,uniq⟩ := existsUnique_admissible_sextic k hk
  have adm := (admissible_upper_iff hk hs.1).2 hs.2.1
  have val := theta_three_eq_of_root G hk ht hs.1 adm ((radical_iff_polynomial hk hs.1 adm).2 hs.2.2)
  refine ⟨h, ⟨hs, by linarith⟩, ?_⟩
  intro y hy
  exact uniq y hy.1

end MycielskiTheta

