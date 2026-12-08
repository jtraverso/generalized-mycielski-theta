module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Finite-sum identities in the reverse direction of the cone SDP.
The graph-dependent spectral witness is an explicit hypothesis. -/

open scoped BigOperators

namespace MycielskiTheta

variable {V : Type*} [Fintype V]

/-- Pair a kernel with inner products, using the weights of a spectral witness. -/
noncomputable def weightedPair (w : V → ℝ) (T k : V → V → ℝ) : ℝ :=
  ∑ u, ∑ v, (w u * T u v * w v) * k u v

theorem weight_sum_eq_one (w : V → ℝ) (T : V → V → ℝ)
    (ht : ∀ u, ∑ v, T u v * w v = w u) (hw : ∑ u, w u * w u = 1) :
    ∑ u, ∑ v, w u * T u v * w v = 1 := by
  calc
    (∑ u, ∑ v, w u * T u v * w v) = ∑ u, w u * (∑ v, T u v * w v) := by
      apply Finset.sum_congr rfl
      intro u _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v _
      ring
    _ = 1 := by simpa only [ht] using hw

/-- On the base or on two consecutive layers, only graph edges survive. -/
theorem compress_strict (G : SimpleGraph V) (w : V → ℝ) (T k : V → V → ℝ)
    (s : ℝ) (ht : ∀ u, ∑ v, T u v * w v = w u)
    (hw : ∑ u, w u * w u = 1)
    (hsupp : ∀ u v, ¬ G.Adj u v → T u v = 0)
    (hedge : ∀ u v, G.Adj u v → k u v = -s) :
    weightedPair w T k = -s := by
  classical
  calc
    weightedPair w T k = (∑ u, ∑ v, w u * T u v * w v) * (-s) := by
      unfold weightedPair
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro u _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro v _
      by_cases h : G.Adj u v
      · rw [hedge u v h]
      · simp [hsupp u v h]
    _ = -s := by rw [weight_sum_eq_one w T ht hw, one_mul]

/-- With nonnegative spectral weights the same computation preserves inequalities. -/
theorem compress_weak (G : SimpleGraph V) (w : V → ℝ) (T k : V → V → ℝ)
    (s : ℝ) (ht : ∀ u, ∑ v, T u v * w v = w u)
    (hw : ∑ u, w u * w u = 1)
    (hsupp : ∀ u v, ¬ G.Adj u v → T u v = 0)
    (hpos : ∀ u v, 0 ≤ w u * T u v * w v)
    (hedge : ∀ u v, G.Adj u v → k u v ≤ -s) :
    weightedPair w T k ≤ -s := by
  classical
  calc
    weightedPair w T k ≤ weightedPair w T (fun _ _ => -s) := by
      unfold weightedPair
      apply Finset.sum_le_sum
      intro u _
      apply Finset.sum_le_sum
      intro v _
      by_cases h : G.Adj u v
      · exact mul_le_mul_of_nonneg_left (hedge u v h) (hpos u v)
      · simp [hsupp u v h]
    _ = -s := compress_strict G w T _ s ht hw hsupp (by intros; rfl)

/-- At the apex the inner product uses squared coordinates of the unit eigenvector. -/
theorem compress_apex (w k : V → ℝ) (s : ℝ)
    (hw : ∑ v, w v * w v = 1) (hk : ∀ v, k v = -s) :
    ∑ v, (w v * w v) * k v = -s := by
  simp only [hk]
  rw [← Finset.sum_mul, hw, one_mul]

end MycielskiTheta
