module

public import ThetaThree
import all ThetaThree

@[expose] public section

noncomputable section

namespace MycielskiTheta

open GeneralizedMycielski.ThreeLayerPolynomial
open scoped BigOperators

private def lo₃ : ℝ := 47352591985448115 / 10000000000000000000
private def hi₃ : ℝ := 47352591985448116 / 10000000000000000000

/-- The certified numerical interval concerns the ordinary complementary theta
of the cone over every graph with input theta three. -/
theorem theta_three_at_three {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    (ht : LovaszTheta.theta Gᶜ = 3) :
    (30047352591985448115 : ℝ)/10000000000000000000 <
      LovaszTheta.theta (generalizedGraph 3 G)ᶜ ∧
    LovaszTheta.theta (generalizedGraph 3 G)ᶜ <
      (30047352591985448116 : ℝ)/10000000000000000000 := by
  have hlo : 0 < polynomial 2 lo₃ := by norm_num [polynomial, lo₃]
  have hhi : polynomial 2 hi₃ < 0 := by norm_num [polynomial, hi₃]
  have hc : Continuous (polynomial 2) := by unfold polynomial; fun_prop
  have hlh : lo₃ ≤ hi₃ := by norm_num [lo₃,hi₃]
  obtain ⟨h, hmem, hz⟩ := intermediate_value_Icc' hlh hc.continuousOn
    (show (0 : ℝ) ∈ Set.Icc (polynomial 2 hi₃) (polynomial 2 lo₃) from ⟨hhi.le,hlo.le⟩)
  have hl : lo₃ < h := lt_of_le_of_ne hmem.1 (by
    intro e
    subst h
    linarith)
  have hu : h < hi₃ := lt_of_le_of_ne hmem.2 (by
    intro e
    subst h
    linarith)
  have hp := lt_trans (show 0 < lo₃ by norm_num [lo₃]) hl
  have hsq := pow_le_pow_left₀ hp.le hu.le 2
  have hbranch : 2*2*h + h^2 < 1 := by
    have bound : 2*2*hi₃ + hi₃^2 < 1 := by norm_num [hi₃]
    linarith
  have hr := (radical_iff_polynomial (k := 2) (by norm_num) hp hbranch).2 hz
  have hg := theta_three_eq_of_root G (k := 2) (by norm_num) (by convert ht using 1 <;> norm_num) hp hbranch hr
  rw [hg]
  dsimp [lo₃] at hl
  dsimp [hi₃] at hu
  constructor <;> linarith

/-- All the vertices of a complete graph give an optimal theta witness for
the complement, given by the all-ones matrix divided by the order. -/
theorem theta_compl_complete {V : Type*} [Fintype V] [Nonempty V] :
    LovaszTheta.theta (⊤ : SimpleGraph V)ᶜ = Fintype.card V := by
  classical
  rw [compl_top]
  let n : ℝ := Fintype.card V
  have hn : 0 < n := by dsimp [n]; exact_mod_cast Fintype.card_pos
  let X : Matrix V V ℝ := n⁻¹ • LovaszTheta.allOnes
  have hfeas : LovaszTheta.Feasible (⊥ : SimpleGraph V) X := by
    refine ⟨LovaszTheta.posSemidef_allOnes.smul (inv_nonneg.mpr hn.le), ?_, ?_⟩
    · change ∑ i : V, n⁻¹ * (1:ℝ) = 1
      simp [n, (show (Fintype.card V : ℝ) ≠ 0 from hn.ne')]
    · intro i j hij
      exact False.elim hij
  have hobj : LovaszTheta.objective X = n := by
    change LovaszTheta.objective (n⁻¹ • (LovaszTheta.allOnes : Matrix V V ℝ)) = n
    rw [LovaszTheta.objective_smul, LovaszTheta.objective_allOnes]
    change n⁻¹ * n^2 = n
    field_simp [hn.ne'] <;> ring
  have lower := LovaszTheta.objective_le_theta hfeas
  rw [hobj] at lower
  exact le_antisymm (LovaszTheta.theta_le_card _) lower

/-- In particular this is the range for the ten-vertex graph M₃(K₃). -/
theorem theta_three_K3 :
    (30047352591985448115 : ℝ)/10000000000000000000 <
      LovaszTheta.theta (generalizedGraph 3 (⊤ : SimpleGraph (Fin 3)))ᶜ ∧
    LovaszTheta.theta (generalizedGraph 3 (⊤ : SimpleGraph (Fin 3)))ᶜ <
      (30047352591985448116 : ℝ)/10000000000000000000 := by
  apply theta_three_at_three
  simpa using theta_compl_complete (V := Fin 3)

end MycielskiTheta
