module

public import KernelCompression
import all KernelCompression

@[expose] public section

noncomputable section

open Matrix Finset
open scoped BigOperators Matrix

namespace MycielskiTheta

/-- The two PSD blocks of the graph-independent cone SDP. The index
`none` is the apex. Its column in the second block vanishes. -/
structure ConeBlocks (r : ℕ) (b s : ℝ) where
  A : Matrix (Option (Fin r)) (Option (Fin r)) ℝ
  B : Matrix (Option (Fin r)) (Option (Fin r)) ℝ
  psdA : A.PosSemidef
  psdB : B.PosSemidef
  unit : ∀ i, A i i + B i i = 1
  apex_zero : ∀ i, B i none = 0
  link : ∀ i j : Fin r, LayerLink i j →
    A (some i) (some j) - b * B (some i) (some j) = -s
  apex : ∀ i : Fin r, i.val + 1 = r → A (some i) none = -s

/-- Removing the apex index leaves an r-by-r positive block that determines
every entry of the second matrix of the SDP. -/
theorem ConeBlocks.reduce_second {r : ℕ} {b s : ℝ} (p : ConeBlocks r b s) :
    ∃ B : Matrix (Fin r) (Fin r) ℝ, B.PosSemidef ∧
      ∀ i j, p.B i j = (match i, j with
        | some u, some v => B u v
        | _, _ => 0) := by
  refine ⟨p.B.submatrix some some, p.psdB.submatrix some, ?_⟩
  rintro (_ | i) (_ | j)
  · exact p.apex_zero none
  · have h : p.B none (some j) = p.B (some j) none := by
      simpa using p.psdB.isHermitian.apply (some j) none
    exact h.trans (p.apex_zero _)
  · exact p.apex_zero _
  · rfl

/-- Compression of any strict coloring of a cone of any height. -/
def GraphPair.toBlocks {V D : Type*} [Fintype V] [Fintype D] [DecidableEq V]
    {G : SimpleGraph V} {b : ℝ} (p : GraphPair G b) (r : ℕ) (s : ℝ)
    (c : ConeVertex r V → D → ℝ)
    (hu : ∀ u, coordDot (c u) (c u) = 1)
    (he : ∀ u v, (generalizedGraph r G).Adj u v → coordDot (c u) (c v) = -s) :
    ConeBlocks r b s := by
  let g : Option (Fin r) → V → D → ℝ := fun i u =>
    match i with | none => c none | some j => c (some (j,u))
  refine { A := coordBlock p.P g, B := coordBlock p.Q g,
           psdA := coordBlock_psd _ p.psdP _, psdB := coordBlock_psd _ p.psdQ _,
           unit := p.block_unit g (by rintro (_ | j) u <;> apply hu),
           apex_zero := ?_, link := ?_, apex := ?_ }
  · intro i
    change (∑ u, ∑ v, p.Q u v * coordDot (g i u) (c none)) = 0
    simp only [← Finset.sum_mul, p.qrow, zero_mul, Finset.sum_const_zero]
  · intro i j hlink
    apply p.block_edge
    intro u v huv
    exact he _ _ (show (generalizedGraph r G).Adj (some (i,u)) (some (j,v)) from ⟨hlink,huv⟩)
  · intro i hi
    have ht (u : V) : coordDot (c (some (i,u))) (c none) = -s :=
      he _ _ (show (generalizedGraph r G).Adj (some (i,u)) none from hi)
    change (∑ u, ∑ v, p.P u v * coordDot (c (some (i,u))) (c none)) = -s
    simp only [ht, ← Finset.sum_mul, p.P_total, one_mul]

/-- Amplitudes along the r layers, extended by the unit apex at position r.
Only the coordinates 0,...,r enter the equations. -/
structure ScalarConePath (r : ℕ) (b s : ℝ) where
  x : ℕ → ℝ
  a : ℕ → ℝ
  xpos : ∀ i, i ≤ r → 0 ≤ x i
  apos : ∀ i, i ≤ r → 0 ≤ a i
  unit : ∀ i, i ≤ r → x i ^ 2 + a i ^ 2 = 1
  base : x 0 ^ 2 - b*a 0 ^ 2 = -s
  apex_x : x r = 1
  apex_a : a r = 0
  step : ∀ i, i < r → s ≤ x i * x (i+1) + b*a i*a (i+1)

private def index (r n : ℕ) : Option (Fin r) := if h : n < r then some ⟨n,h⟩ else none

private theorem index_self (r : ℕ) : index r r = none := by simp [index]
private theorem index_eq {r n : ℕ} (h : n < r) : index r n = some ⟨n,h⟩ := by simp [index,h]

/-- Extract the two nonnegative square roots of the diagonals. -/
def ConeBlocks.toScalar {r : ℕ} (hr : 0 < r) {b s : ℝ} (hb : 0 ≤ b) (p : ConeBlocks r b s) :
    ScalarConePath r b s := by
  let x := fun i : ℕ => Real.sqrt (p.A (index r i) (index r i))
  let a := fun i : ℕ => Real.sqrt (p.B (index r i) (index r i))
  have hx (i : ℕ) : x i ^ 2 = p.A (index r i) (index r i) := Real.sq_sqrt p.psdA.diag_nonneg
  have ha (i : ℕ) : a i ^ 2 = p.B (index r i) (index r i) := Real.sq_sqrt p.psdB.diag_nonneg
  have htop : p.A none none = 1 := by linarith only [p.unit none, p.apex_zero none]
  have xtop : x r = 1 := by simp [x,index_self,htop]
  have atop : a r = 0 := by simp [a,index_self,p.apex_zero]
  refine {x := x, a := a, xpos := fun _ _ => Real.sqrt_nonneg _, apos := fun _ _ => Real.sqrt_nonneg _,
          unit := fun i _ => by rw [hx,ha]; exact p.unit _,
          base := ?_, apex_x := xtop, apex_a := atop, step := ?_}
  · rw [hx,ha,index_eq hr]
    exact p.link _ _ (Or.inl ⟨rfl,rfl⟩)
  · intro i hi
    let u : Fin r := ⟨i,hi⟩
    by_cases h : i+1 < r
    · let v : Fin r := ⟨i+1,h⟩
      have eql := p.link u v (Or.inr (Or.inl rfl))
      have aa := (block_entry_bounds p.psdA (some u) (some v)).1
      have bb := mul_le_mul_of_nonneg_left (block_entry_bounds p.psdB (some u) (some v)).2 hb
      simp only [x,a,index_eq hi,index_eq h]
      dsimp only [u,v] at eql aa bb
      nlinarith only [eql,aa,bb]
    · have het : i+1=r := by omega
      have eqap := p.apex u het
      have aa := (block_entry_bounds p.psdA (some u) none).1
      rw [htop,Real.sqrt_one,mul_one,eqap] at aa
      rw [het,xtop,atop,mul_one,mul_zero,add_zero]
      change s ≤ Real.sqrt (p.A (index r i) (index r i))
      rw [index_eq hi]
      dsimp only [u] at aa
      linarith

end MycielskiTheta
