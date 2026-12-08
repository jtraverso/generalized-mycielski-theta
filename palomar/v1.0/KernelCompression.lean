module

public import SpectralPair
import all SpectralPair
public import Coloring
import all Coloring
public import Mathlib.Tactic

@[expose] public section

noncomputable section

open Matrix Finset
open scoped BigOperators Matrix
namespace MycielskiTheta

variable {V D I : Type*} [Fintype V] [Fintype D]

def coordBlock (K : Matrix V V ℝ) (c : I → V → D → ℝ) : Matrix I I ℝ :=
  fun i j => ∑ u, ∑ v, K u v * coordDot (c i u) (c j v)

/-- The layer compression is a sum of congruences of the original positive
kernel, one for each coordinate of the graph coloring. -/
theorem coordBlock_psd (K : Matrix V V ℝ) (pos : K.PosSemidef) (c : I → V → D → ℝ) :
    (coordBlock K c).PosSemidef := by
  classical
  let L : D → Matrix I V ℝ := fun d i u => c i u d
  have heq : (∑ d, L d * K * (L d)ᴴ) = coordBlock K c := by
    ext i j
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial,
      coordBlock, coordDot, L]
    let f := fun (d : D) (v u : V) => K u v * (c i u d * c j v d)
    calc
      _ = ∑ d, ∑ v, ∑ u, f d v u := by
        apply Finset.sum_congr rfl; intro d _
        apply Finset.sum_congr rfl; intro v _
        change (∑ u, c i u d * K u v) * c j v d = ∑ u, f d v u
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl; intro u _
        dsimp [f]; ring
      _ = ∑ v, ∑ d, ∑ u, f d v u := Finset.sum_comm
      _ = ∑ v, ∑ u, ∑ d, f d v u := by
        apply Finset.sum_congr rfl; intro v _
        exact Finset.sum_comm
      _ = ∑ u, ∑ v, ∑ d, f d v u := Finset.sum_comm
      _ = _ := by simp only [f, Finset.mul_sum]
  rw [← heq]
  exact Matrix.posSemidef_sum _ (fun d _ => pos.mul_mul_conjTranspose_same (L d))

/-- Two-by-two principal minors give both signs of the bound used on a link. -/
theorem block_entry_bounds {K : Matrix I I ℝ} (pos : K.PosSemidef) (i j : I) :
    -(Real.sqrt (K i i) * Real.sqrt (K j j)) ≤ K i j ∧
    K i j ≤ Real.sqrt (K i i) * Real.sqrt (K j j) := by
  classical
  let e : Fin 2 → I := ![i,j]
  have hm := (pos.submatrix e).det_nonneg
  have hsym : K j i = K i j := by simpa using pos.isHermitian.apply i j
  simp [e, Matrix.det_fin_two, Matrix.submatrix, hsym] at hm
  have hi := Real.sq_sqrt (pos.diag_nonneg (i := i))
  have hj := Real.sq_sqrt (pos.diag_nonneg (i := j))
  have hs : (K i j)^2 ≤ (Real.sqrt (K i i)*Real.sqrt (K j j))^2 := by
    rw [mul_pow, hi, hj]
    nlinarith only [hm]
  have hp : 0 ≤ Real.sqrt (K i i)*Real.sqrt (K j j) := by positivity
  constructor <;> by_contra! h
  · nlinarith only [hs, mul_pos (by linarith : 0 < -K i j - Real.sqrt (K i i)*Real.sqrt (K j j))
      (by linarith : 0 < -K i j + Real.sqrt (K i i)*Real.sqrt (K j j))]
  · nlinarith only [hs, mul_pos (by linarith : 0 < K i j - Real.sqrt (K i i)*Real.sqrt (K j j))
      (by linarith : 0 < K i j + Real.sqrt (K i i)*Real.sqrt (K j j))]

variable [DecidableEq V] {G : SimpleGraph V} {b : ℝ}

theorem GraphPair.block_unit (p : GraphPair G b) (c : I → V → D → ℝ)
    (hu : ∀ i u, coordDot (c i u) (c i u) = 1) (i : I) :
    coordBlock p.P c i i + coordBlock p.Q c i i = 1 := by
  unfold coordBlock
  simp only [← Finset.sum_add_distrib, ← add_mul, p.diag_sum, ite_mul, zero_mul]
  simpa [hu] using p.total

theorem GraphPair.block_edge (p : GraphPair G b) (c : I → V → D → ℝ) (i j : I) (s : ℝ)
    (he : ∀ u v, G.Adj u v → coordDot (c i u) (c j v) = -s) :
    coordBlock p.P c i j - b * coordBlock p.Q c i j = -s := by
  unfold coordBlock
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
  calc
    _ = ∑ u, ∑ v, (p.P u v - b*p.Q u v) * (-s) := by
      apply Finset.sum_congr rfl; intro u _
      apply Finset.sum_congr rfl; intro v _
      rw [← mul_assoc, ← sub_mul]
      by_cases hij : G.Adj u v
      · rw [he u v hij]
      · simp only [p.support u v hij, zero_mul]
    _ = -s := by simp only [← Finset.sum_mul, p.normalized, one_mul]

theorem GraphPair.P_total (p : GraphPair G b) : (∑ u, ∑ v, p.P u v) = 1 := by
  have h : ∀ u, (∑ v, p.P u v) = p.mass u := by
    intro u
    have hh : (∑ v, (p.P u v + p.Q u v)) = p.mass u := by simp [p.diag_sum]
    rwa [Finset.sum_add_distrib, p.qrow, add_zero] at hh
  simpa only [h] using p.total

end MycielskiTheta
