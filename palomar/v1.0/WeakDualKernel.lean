module

public import WeakDualWeight
import all WeakDualWeight
public import WeakParameter
import all WeakParameter
public import WeakCompression
import all WeakCompression

@[expose] public section

noncomputable section
open Finset Matrix
open scoped BigOperators Matrix MatrixOrder
namespace MycielskiTheta

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Schur multiplication of the optimal Gram matrix with the dual
multipliers gives two positive kernels with nonnegative edge weights. -/
def WeakDualWeight.toKernel {G : SimpleGraph V} {b : ℝ} {U : Matrix V V ℝ}
    (w : WeakDualWeight G b U) (hb : 0 < b) (hU : WeakGram G b U) : WeakGraphPair G b := by
  let t := ∑ i, ∑ j, w.X i j
  have ht : 0 < t := w.positive
  let P := t⁻¹ • w.X
  let Q := (t⁻¹*b⁻¹) • (w.X.hadamard U)
  have ppos : P.PosSemidef := w.psd.smul (inv_nonneg.mpr ht.le)
  have qpos : Q.PosSemidef := (w.psd.hadamard hU.1).smul (mul_nonneg (inv_nonneg.mpr ht.le) (inv_nonneg.mpr hb.le))
  have pentry i j : P i j = t⁻¹*w.X i j := rfl
  have qentry i j : Q i j = (t⁻¹*b⁻¹)*(w.X i j*U i j) := rfl
  have ptotal : (∑ i, ∑ j, P i j) = 1 := by
    simp only [pentry, ← Finset.mul_sum]
    exact inv_mul_cancel₀ ht.ne'
  have qtotal : (∑ i, ∑ j, Q i j) = 0 := by
    simp only [qentry,← Finset.mul_sum,w.orthogonal,mul_zero]
  have qrow : Q *ᵥ (fun _ => (1:ℝ)) = 0 := qpos.dotProduct_mulVec_zero_iff.mp
    (by simpa [Matrix.mulVec,dotProduct] using qtotal)
  let m (i : V) := P i i + Q i i
  have diag (i j : V) : P i j + Q i j = if i=j then m i else 0 := by
    by_cases e : i=j
    · subst j; simp [m]
    · rw [if_neg e,pentry,qentry]
      by_cases a : G.Adj i j
      · rw [w.active _ _ a]
        field_simp [hb.ne'] <;> ring
      · simp [w.outside _ _ e a]
  have mass : (∑ i, m i) = 1 := by
    calc
      _ = ∑ i, ∑ j, (P i j + Q i j) := by simp [diag]
      _ = 1 := by simp only [Finset.sum_add_distrib,ptotal,qtotal,add_zero]
  have supp (i j : V) (h : ¬G.Adj i j) : P i j-b*Q i j=0 := by
    rw [pentry,qentry]
    by_cases e : i = j
    · subst j; rw [hU.2.1]
      field_simp [hb.ne'] <;> ring
    · simp [w.outside _ _ e h]
  refine { P := P, Q := Q, mass := m, psdP := ppos, psdQ := qpos, diag_sum := diag,
           total := mass, support := supp, normalized := ?_, qrow := ?_, weights := ?_, prow := ?_ }
  · simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, ptotal,qtotal,mul_zero,sub_zero]
  · intro i
    simpa [Matrix.mulVec,dotProduct] using congrFun qrow i
  · intro i j
    by_cases a : G.Adj i j
    · rw [pentry,qentry,w.active _ _ a]
      have hP := w.nonneg i j
      have ht' := inv_nonneg.mpr ht.le
      have hb' := inv_nonneg.mpr hb.le
      calc
        0 ≤ t⁻¹*w.X i j + b*((t⁻¹*b⁻¹)*(b*w.X i j)) := by positivity
        _ = _ := by ring
    · rw [supp _ _ a]
  · intro i; exact Finset.sum_nonneg fun j _ => mul_nonneg (inv_nonneg.mpr ht.le) (w.nonneg i j)

/-- The optimal slope forbids strict improvement even if the diagonal
constraints are relaxed to strict upper bounds. Adding a positive diagonal
restores unit norms, and the finite minimum of the edge margins improves the slope. -/
private theorem weak_slope_infeasible (G : SimpleGraph V) {a b : V} (edge : G.Adj a b)
    (Z : Matrix V V ℝ) (hZ : Z.PosSemidef) :
    ¬ ∀ ij, weakRead G Z ij < weakBox G (weakSlope G) ij := by
  classical
  intro h
  let edges := Finset.univ.filter fun ij : V × V => G.Adj ij.1 ij.2
  have hn : edges.Nonempty := ⟨(a,b),by simp [edges,edge]⟩
  let s := edges.inf' hn fun ij => -Z ij.1 ij.2
  have he (i j : V) (e : G.Adj i j) : Z i j < -weakSlope G := by
    simpa [weakRead,weakBox,e] using h (i,j)
  have hd i : Z i i ≤ 1 := by
    have := h (i,i)
    simp [weakRead,weakBox] at this
    exact this.le
  have hs : weakSlope G < s := by
    apply (Finset.lt_inf'_iff hn).2
    rintro ⟨i,j⟩ hij
    have a : G.Adj i j := (Finset.mem_filter.mp hij).2
    linarith only [he i j a]
  let D := Matrix.diagonal fun i => 1 - Z i i
  have hD : D.PosSemidef := Matrix.PosSemidef.diagonal (fun i => sub_nonneg.mpr (hd i))
  have hf : WeakGram G s (Z+D) := by
    refine ⟨hZ.add hD, ?_, ?_⟩
    · intro i
      simp [D] <;> ring
    · intro i j e
      have hin : (i,j) ∈ edges := by simp [edges,e]
      have hv := Finset.inf'_le (fun ij : V × V => -Z ij.1 ij.2) hin
      change s ≤ -Z i j at hv
      simp [D,Matrix.diagonal_apply,e.ne] <;> linarith
  exact hs.not_ge ((weakSlope_greatest G edge).2 ⟨_,hf⟩)

/-- Every finite graph with an edge has an optimal weak kernel for its
actual vector chromatic number. -/
theorem exists_weak_kernel (G : SimpleGraph V) {a b : V} (edge : G.Adj a b) :
    Nonempty (WeakGraphPair G (weakSlope G)) := by
  obtain ⟨U,hU⟩ := (weakSlope_greatest G edge).1
  obtain ⟨w⟩ := exists_weak_dual_weight G _ U hU.1 hU.2.1 hU.2.2
    (weak_slope_infeasible G edge)
  exact ⟨w.toKernel (weakSlope_pos G edge) hU⟩

end MycielskiTheta
