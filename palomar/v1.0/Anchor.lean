module

public import ThetaThree
import all ThetaThree
public import SevenAngle
import all SevenAngle

@[expose] public section

noncomputable section
namespace MycielskiTheta
open GeneralizedMycielski.ThreeLayerPolynomial

/-- Exact evaluation on the whole theta-two fiber, in particular the edge
whose three-layer cone is the seven-cycle. -/
theorem theta_three_at_two {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    (ht : LovaszTheta.theta Gᶜ = 2) :
    LovaszTheta.theta (generalizedGraph 3 G)ᶜ = 1 + 1 / Real.cos (Real.pi / 7) := by
  let c := Real.cos (Real.pi/7)
  let h := 1/c-1
  obtain ⟨hh,hadm,hpoly⟩ := admissible_sextic_sec_pi_seven
  have hv := theta_three_eq_of_root G (k := 1) (h := h) (by norm_num) (by convert ht using 1 <;> norm_num) hh hadm
    ((radical_iff_polynomial (by norm_num) hh hadm).2 hpoly)
  change LovaszTheta.theta (generalizedGraph 3 G)ᶜ = 1+1/c
  rw [hv]
  dsimp only [h]
  ring

/-- The concrete one-edge input reaches the exact anchor. -/
theorem theta_three_K2 :
    LovaszTheta.theta (generalizedGraph 3 (⊤ : SimpleGraph (Fin 2)))ᶜ =
      1 + 1 / Real.cos (Real.pi / 7) := by
  apply theta_three_at_two
  apply le_antisymm
  · simpa using LovaszTheta.theta_le_card ((⊤ : SimpleGraph (Fin 2))ᶜ)
  · apply two_le_theta_compl_of_edge _ (a := 0) (b := 1)
    decide

end MycielskiTheta
