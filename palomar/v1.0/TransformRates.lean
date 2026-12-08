module

public import WeakTransform
import all WeakTransform
public import AngleAsymptotic
import all AngleAsymptotic
public import ExponentialTransform
import all ExponentialTransform
public import InputThree
import all InputThree
public import AngleOptimal
import all AngleOptimal

@[expose] public section

noncomputable section
namespace MycielskiTheta
open Asymptotics Filter

/-- The value and height asymptotic at the endpoint of the real domain. -/
theorem coneTransform_at_two {r : ℕ} (hr : 0 < r) :
    coneTransform r 2 = 1+1/Real.cos (Real.pi/(2*(r:ℝ)+1)) := by
  let G : SimpleGraph (Fin 2) := ⊤
  have ht : LovaszTheta.theta Gᶜ = 2 := by simpa [G] using theta_compl_complete (V := Fin 2)
  have h := theta_eq_coneTransform G hr
  rw [ht] at h
  exact h.symm.trans (theta_at_two_all_heights G ht hr)

theorem coneTransform_at_two_asymptotic :
    (fun r : ℕ => coneTransform r 2 - 2) ~[atTop] (fun r : ℕ => Real.pi^2/(8*(r:ℝ)^2)) := by
  let G : SimpleGraph (Fin 2) := ⊤
  have ht : LovaszTheta.theta Gᶜ = 2 := by simpa [G] using theta_compl_complete (V := Fin 2)
  apply (theta_at_two_increment_asymptotic G ht).congr_left
  filter_upwards [eventually_ge_atTop (1:ℕ)] with r hr
  rw [theta_eq_coneTransform G (by omega : 0<r),ht]

/-- The optimal weak coloring also lifts from any supplied coordinate
space to that same space with one extra coordinate. -/
theorem weak_optimal_add_coordinate {V D : Type*} [Fintype V] [Fintype D]
    (G : SimpleGraph V) {u v : V} (e : G.Adj u v) {r : ℕ} (hr : 0 < r)
    (c : V → D → ℝ) (hu : ∀ x, coordDot (c x) (c x)=1)
    (he : ∀ x y, G.Adj x y → coordDot (c x) (c y) ≤ -weakSlope G) :
    ∃ y : ConeVertex r V → Option D → ℝ, (∀ x, coordDot (y x) (y x)=1) ∧
      ∀ x z, (generalizedGraph r G).Adj x z →
        coordDot (y x) (y z) ≤ -weakSlope (generalizedGraph r G) := by
  have hp := weakSlope_pos G e
  obtain ⟨U,hU⟩ := (weakSlope_greatest G e).1
  have hs := weak_cone_scalar_optimum G e hr
  obtain ⟨p⟩ := exists_optimal_saturated hr hp (weakGram_slope_le_one e hU)
  rw [hs.csSup_eq] at p
  let q := p.signed
  exact ⟨q.extend c,q.unit_lift c hu,fun _ _ h => q.weak_edge_lift c he h⟩

end MycielskiTheta
