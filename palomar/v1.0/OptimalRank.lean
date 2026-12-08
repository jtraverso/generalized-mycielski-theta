module

public import AngleOptimal
import all AngleOptimal
public import ScalarDomain
import all ScalarDomain
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section

noncomputable section
namespace MycielskiTheta

private theorem one_le_rank_of_diag {I : Type*} [Fintype I] (A : Matrix I I ℝ)
    (i : I) (hn : A i i ≠ 0) : 1 ≤ A.rank := by
  classical
  let e (_ : Fin 1) := i
  have h : (A.submatrix e e).det ≠ 0 := by simpa [Matrix.det_fin_one,e] using hn
  have hr := Matrix.rank_submatrix_le A e e
  rw [Matrix.rank_of_det_ne_zero h,Fintype.card_fin] at hr
  exact hr

/-- Both semidefinite blocks have rank exactly one at a common optimum
for every real base slope 0 < b ≤ 1 and positive height. -/
theorem exists_rank_one_optimum {r : ℕ} (hr : 0 < r) {b : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) :
    ∃ s, IsGreatest {u : ℝ | 0 < u ∧ Nonempty (ScalarConePath r b u)} s ∧
      ∃ q : ConeBlocks r b s, q.A.rank = 1 ∧ q.B.rank = 1 := by
  classical
  have hm := real_scalar_optimum hr hb hb1
  obtain ⟨p⟩ := exists_optimal_saturated hr hb hb1
  obtain ⟨q,v,w,ha,hbq⟩ := p.signed.rank_one_blocks
  refine ⟨_,hm,q,le_antisymm (by rw [ha]; exact Matrix.rank_vecMulVec_le v v) ?_,
    le_antisymm (by rw [hbq]; exact Matrix.rank_vecMulVec_le w w) ?_⟩
  · apply one_le_rank_of_diag _ none
    have h := q.unit none
    rw [q.apex_zero,add_zero] at h
    exact h.trans_ne one_ne_zero
  · let i : Fin r := ⟨0,hr⟩
    apply one_le_rank_of_diag _ (some i)
    intro h
    have hl := q.link i i (Or.inl ⟨rfl,rfl⟩)
    rw [h,mul_zero,sub_zero] at hl
    have hd : 0 ≤ q.A (some i) (some i) := q.psdA.diag_nonneg
    linarith only [hl,hd,hm.1.1]

end MycielskiTheta
