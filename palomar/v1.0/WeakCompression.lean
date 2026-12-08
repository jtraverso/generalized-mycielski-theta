module

public import ConeBlocks
import all ConeBlocks
public import Optimality
import all Optimality

@[expose] public section

noncomputable section
open Matrix Finset Set
open scoped BigOperators Matrix
namespace MycielskiTheta

/-- An optimal weak-coloring kernel carries nonnegative edge weights. -/
structure WeakGraphPair {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (b : ℝ)
    extends GraphPair G b where
  weights : ∀ i j, 0 ≤ P i j - b * Q i j
  prow : ∀ i, 0 ≤ ∑ j, P i j

/-- Normalize a relaxed basal inequality by clipping the whole path at the
required initial amplitude. The apex is fixed by the same operation. -/
def repairScalarBase {r : ℕ} {b s : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1) (hs : 0 ≤ s)
    (x a : ℕ → ℝ) (hx : ∀ i, i ≤ r → 0 ≤ x i) (ha : ∀ i, i ≤ r → 0 ≤ a i)
    (hu : ∀ i, i ≤ r → x i^2+a i^2=1) (hbase : x 0^2-b*a 0^2 ≤ -s)
    (hax : x r=1) (hstep : ∀ i, i < r → s ≤ x i*x (i+1)+b*a i*a (i+1)) :
    ScalarConePath r b s := by
  let c := Real.sqrt ((b-s)/(1+b))
  have h0 := hu 0 (Nat.zero_le _)
  have hden : 0 < 1+b := by linarith
  have hraw : x 0^2*(1+b) ≤ b-s := by
    nlinarith only [hbase,congrArg (fun z : ℝ => b*z) h0]
  have hsb : s ≤ b := by nlinarith only [hraw,mul_nonneg (sq_nonneg (x 0)) hden.le]
  have hc0 : 0 ≤ c := Real.sqrt_nonneg _
  have hcs : c^2=(b-s)/(1+b) := Real.sq_sqrt (div_nonneg (sub_nonneg.mpr hsb) hden.le)
  have hce : c^2*(1+b)=b-s := (eq_div_iff hden.ne').1 hcs
  have hc1 : c ≤ 1 := by
    have hbound : c^2 ≤ 1 := by rw [hcs]; exact (div_le_one hden).2 (by linarith)
    nlinarith only [hbound,sq_nonneg (c-1)]
  have hbc : x 0 ≤ c := by
    have h := (mul_le_mul_iff_left₀ hden).mp (hraw.trans_eq hce.symm)
    by_contra! hh
    nlinarith only [h,mul_pos (sub_pos.mpr hh) (show 0 < x 0+c by linarith only [hh,hc0])]
  let y (i : ℕ) := max (x i) c
  let d (i : ℕ) := Real.sqrt (1-y i^2)
  have hxm i (hi : i ≤ r) : x i ∈ Icc (0:ℝ) 1 :=
    ⟨hx i hi,by nlinarith only [hu i hi,sq_nonneg (a i),sq_nonneg (x i-1)]⟩
  have hym i (hi : i ≤ r) : y i ∈ Icc (0:ℝ) 1 :=
    ⟨hc0.trans (le_max_right _ _),max_le (hxm i hi).2 hc1⟩
  have hd i (hi : i ≤ r) : d i^2=1-y i^2 := by
    apply Real.sq_sqrt
    nlinarith only [mul_nonneg (sub_nonneg.mpr (hym i hi).2) (by linarith only [(hym i hi).1] : 0 ≤ 1+y i)]
  have old i (hi : i ≤ r) : Real.sqrt (1-x i^2)=a i := by
    rw [show 1-x i^2=a i^2 by linarith only [hu i hi],Real.sqrt_sq (ha i hi)]
  have y0 : y 0=c := max_eq_right hbc
  have yr : y r=1 := by simp [y,hax,max_eq_left hc1]
  refine ⟨y,d,fun i hi => (hym i hi).1,fun _ _ => Real.sqrt_nonneg _,
    fun i hi => by rw [hd i hi]; ring, ?_,yr,?_,?_⟩
  · rw [hd 0 (Nat.zero_le _),y0]; nlinarith only [hce]
  · simp [d,yr]
  · intro i hi
    apply clamp_circle_link hb hb' hsb (hxm i hi.le) (hxm (i+1) hi) ⟨hc0,hc1⟩
    simpa only [old i hi.le,old (i+1) hi] using hstep i hi

variable {V D : Type*} [Fintype V] [Fintype D] [DecidableEq V]

theorem WeakGraphPair.block_edge_le {G : SimpleGraph V} {b : ℝ} (p : WeakGraphPair G b)
    {I : Type*} (g : I → V → D → ℝ) (i j : I) (s : ℝ)
    (he : ∀ u v, G.Adj u v → coordDot (g i u) (g j v) ≤ -s) :
    coordBlock p.P g i j - b * coordBlock p.Q g i j ≤ -s := by
  unfold coordBlock
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ u, ∑ v, (p.P u v-b*p.Q u v)*(-s) := by
      apply Finset.sum_le_sum; intro u _
      apply Finset.sum_le_sum; intro v _
      rw [← mul_assoc, ← sub_mul]
      by_cases h : G.Adj u v
      · exact mul_le_mul_of_nonneg_left (he _ _ h) (p.weights ..)
      · simp only [p.support _ _ h,zero_mul,le_refl]
    _ = -s := by simp only [← Finset.sum_mul,p.normalized,one_mul]

/-- The compressed diagonal norms from any weak coloring give an exact
scalar path at the original slope. -/
def WeakGraphPair.toScalar {G : SimpleGraph V} {b s : ℝ} (p : WeakGraphPair G b)
    {r : ℕ} (hr : 0 < r) (hb : 0 ≤ b) (hb' : b ≤ 1) (hs : 0 ≤ s)
    (c : ConeVertex r V → D → ℝ) (hu : ∀ u, coordDot (c u) (c u) = 1)
    (he : ∀ u v, (generalizedGraph r G).Adj u v → coordDot (c u) (c v) ≤ -s) :
    ScalarConePath r b s := by
  let g (i : ℕ) (u : V) := if h : i < r then c (some (⟨i,h⟩,u)) else c none
  let A := coordBlock p.P g
  let B := coordBlock p.Q g
  have hA : A.PosSemidef := coordBlock_psd _ p.psdP _
  have hB : B.PosSemidef := coordBlock_psd _ p.psdQ _
  let x (i : ℕ) := Real.sqrt (A i i)
  let a (i : ℕ) := Real.sqrt (B i i)
  have hx i : x i^2=A i i := Real.sq_sqrt hA.diag_nonneg
  have ha i : a i^2=B i i := Real.sq_sqrt hB.diag_nonneg
  have unit i : x i^2+a i^2=1 := by
    rw [hx,ha]
    exact p.toGraphPair.block_unit g (by intro j u; unfold g; split <;> apply hu) i
  have linkLe {i j : ℕ} (hi : i < r) (hj : j < r) (hl : LayerLink (⟨i,hi⟩ : Fin r) ⟨j,hj⟩) :
      A i j-b*B i j ≤ -s := by
    apply p.block_edge_le
    intro u v huv
    simpa only [g,dif_pos hi,dif_pos hj] using he (some (⟨i,hi⟩,u)) (some (⟨j,hj⟩,v)) ⟨hl,huv⟩
  have top : A r r=1 := by
    change (∑ u, ∑ v, p.P u v * coordDot (g r u) (g r v)) = 1
    simpa [g,hu] using p.toGraphPair.P_total
  have xtop : x r=1 := by simp [x,top]
  have atop : a r=0 := by have h := unit r; rw [xtop] at h; nlinarith only [h]
  refine repairScalarBase hb hb' hs x a (fun _ _ => Real.sqrt_nonneg _) (fun _ _ => Real.sqrt_nonneg _)
    (fun i _ => unit i) ?_ xtop ?_
  · rw [hx,ha]; exact linkLe hr hr (Or.inl ⟨rfl,rfl⟩)
  · intro i hi
    by_cases hj : i+1 < r
    · have low := (block_entry_bounds hA i (i+1)).1
      have up := mul_le_mul_of_nonneg_left (block_entry_bounds hB i (i+1)).2 hb
      change -(x i*x (i+1)) ≤ _ at low
      change _ ≤ b*(a i*a (i+1)) at up
      nlinarith only [linkLe hi hj (Or.inr (Or.inl rfl)),low,up]
    · have hjr : i+1=r := by omega
      have apex (u : V) : coordDot (g i u) (c none) ≤ -s := by
        simpa only [g,dif_pos hi] using he (some (⟨i,hi⟩,u)) none hjr
      have cross : A i r ≤ -s := by
        change (∑ u, ∑ v, p.P u v * coordDot (g i u) (g r v)) ≤ -s
        have gtop (v : V) : g r v = c none := by simp [g]
        simp only [gtop,← Finset.sum_mul]
        calc
          _ ≤ ∑ u, (∑ v, p.P u v)*(-s) := by
            apply Finset.sum_le_sum; intro u _
            apply mul_le_mul_of_nonneg_left (apex u) (p.prow u)
          _ = -s := by rw [← Finset.sum_mul,p.toGraphPair.P_total,one_mul]
      have low := (block_entry_bounds hA i r).1
      change -(x i*x r) ≤ A i r at low
      rw [xtop,mul_one] at low
      rw [hjr,xtop,atop,mul_one,mul_zero,add_zero]
      linarith only [low,cross]

end MycielskiTheta
