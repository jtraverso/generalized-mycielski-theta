module

public import LovaszTheta.Duality
public import Lift
import all Lift
public import Mathlib.Tactic

@[expose] public section

noncomputable section

open Matrix Finset
open scoped BigOperators MatrixOrder

namespace MycielskiTheta

variable {V : Type*} [Fintype V]

/-- A single edge gives a trace-one rank-one primal witness with objective two. -/
theorem two_le_theta_compl_of_edge (G : SimpleGraph V) {a b : V} (hab : G.Adj a b) :
    2 ≤ LovaszTheta.theta Gᶜ := by
  classical
  let x : V → ℝ := fun i => (if i=a then 1 else 0) + (if i=b then 1 else 0)
  let X := (1/2 : ℝ) • Matrix.vecMulVec x x
  have hentry (i j : V) : X i j = 1/2*(x i*x j) := rfl
  have hsum : ∑ i, x i = 2 := by
    simp [x, Finset.sum_add_distrib]
    <;> norm_num
  have hsquare (i : V) : x i*x i = x i := by
    by_cases h : i = a
    · subst i
      simp [x,hab.ne]
    · by_cases h' : i = b <;> simp [x,h,h',hab.ne.symm]
  have hpsd : (Matrix.vecMulVec x x).PosSemidef := by
    simpa using Matrix.posSemidef_vecMulVec_self_star x
  have hfeas : LovaszTheta.Feasible Gᶜ X := by
    refine ⟨hpsd.smul (by norm_num : (0:ℝ) ≤ 1/2), ?_, ?_⟩
    · change ∑ i, X i i = 1
      simp_rw [hentry,hsquare]
      rw [← Finset.mul_sum,hsum]
      norm_num
    · intro i j hij
      have hmem (u : V) (hu : x u ≠ 0) : u=a ∨ u=b := by
        by_cases ea : u=a
        · exact Or.inl ea
        by_cases eb : u=b
        · exact Or.inr eb
        exact (hu (by simp [x,ea,eb])).elim
      by_cases hi : x i = 0
      · simp [hentry,hi]
      by_cases hj : x j = 0
      · simp [hentry,hj]
      have he := (SimpleGraph.compl_adj G i j).1 hij
      rcases hmem i hi with ei | ei <;> rcases hmem j hj with ej | ej <;> subst i <;> subst j
      · exact (he.1 rfl).elim
      · exact (he.2 hab).elim
      · exact (he.2 hab.symm).elim
      · exact (he.1 rfl).elim
  have hobj : LovaszTheta.objective X = 2 := by
    unfold LovaszTheta.objective
    have hrow (i : V) : (∑ j, X i j) = x i := by
      simp_rw [hentry, ← mul_assoc]
      rw [← Finset.mul_sum,hsum]
      ring
    simpa only [hrow] using hsum
  simpa only [hobj] using LovaszTheta.objective_le_theta hfeas

/-- Every positive-height cone on a nonempty vertex type has its apex edge. -/
theorem cone_has_edge [Nonempty V] (G : SimpleGraph V) {r : ℕ} (hr : 0 < r) :
    ∃ u v, (generalizedGraph r G).Adj u v := by
  classical
  let i : Fin r := ⟨r-1, by omega⟩
  refine ⟨none, some (i, Classical.choice (inferInstance : Nonempty V)), ?_⟩
  change r-1+1 = r
  omega

theorem two_le_theta_compl_cone [Nonempty V] (G : SimpleGraph V) {r : ℕ} (hr : 0 < r) :
    2 ≤ LovaszTheta.theta (generalizedGraph r G)ᶜ := by
  obtain ⟨u,v,he⟩ := cone_has_edge G hr
  exact two_le_theta_compl_of_edge _ he

/-- With at least one vertex and no edges, complementary theta is one. -/
theorem theta_compl_of_no_edges [Nonempty V] (G : SimpleGraph V)
    (hn : ∀ i j, ¬ G.Adj i j) : LovaszTheta.theta Gᶜ = 1 := by
  classical
  apply le_antisymm _ (LovaszTheta.one_le_theta Gᶜ)
  apply LovaszTheta.theta_le_of_majorant (B := (1 : Matrix V V ℝ))
  · simpa using (Matrix.PosSemidef.zero (n := V) (R := ℝ))
  · intro i j h
    by_cases he : i=j
    · subst j
      simp
    · exact (h ((SimpleGraph.compl_adj G i j).2 ⟨he,hn i j⟩)).elim

private theorem theta_compl_le_two_of_sign [Nonempty V] (G : SimpleGraph V)
    (f : V → ℝ) (hf : ∀ i, f i * f i = 1)
    (he : ∀ i j, G.Adj i j → f i * f j = -1) : LovaszTheta.theta Gᶜ ≤ 2 := by
  classical
  let K := Matrix.vecMulVec f f
  let B := (2 : ℝ) • (1 : Matrix V V ℝ) - K
  apply LovaszTheta.theta_le_of_majorant (B := B)
  · dsimp only [B]
    rw [sub_sub_cancel]
    simpa [K] using Matrix.posSemidef_vecMulVec_self_star f
  · intro i j h
    by_cases hij : i = j
    · subst j
      norm_num [B,K,Matrix.vecMulVec,hf]
    · have hadj : G.Adj i j := by
        by_contra hn
        exact h ((SimpleGraph.compl_adj G i j).2 ⟨hij,hn⟩)
      simp [B,K,Matrix.vecMulVec,hij,Matrix.one_apply,he i j hadj]

/-- The edgeless branch is independent of the number of positive-height layers. -/
theorem theta_compl_cone_of_no_edges [Nonempty V] (G : SimpleGraph V)
    (hn : ∀ i j, ¬ G.Adj i j) {r : ℕ} (hr : 0 < r) :
    LovaszTheta.theta (generalizedGraph r G)ᶜ = 2 := by
  let f : ConeVertex r V → ℝ := fun u => if u.isNone then 1 else -1
  apply le_antisymm _ (two_le_theta_compl_cone G hr)
  apply theta_compl_le_two_of_sign _ f
  · rintro (_ | ⟨i,x⟩) <;> norm_num [f]
  · rintro (_ | ⟨i,x⟩) (_ | ⟨j,y⟩) h
    · exact False.elim h
    · norm_num [f]
    · norm_num [f]
    · exact (hn x y h.2).elim

end MycielskiTheta
