module

public import Lift
import all Lift
public import Mathlib.Tactic.Ring

@[expose] public section

/-! A certified rank-one pair of Gram blocks lifts a vector coloring across
the generalized Mycielski construction using one extra real coordinate. -/

noncomputable section

namespace MycielskiTheta

open scoped BigOperators

/-- Euclidean dot product in real coordinates on a finite index type. -/
def coordDot {D : Type*} [Fintype D] (x y : D → ℝ) : ℝ :=
  ∑ d, x d * y d

/-- Signed first coordinate and nonnegative scale for each old color vector.
The apex is represented by its first coordinate alone. -/
structure SignedAmplitudes (r : ℕ) (b ρ : ℝ) where
  first : Fin r → ℝ
  scale : Fin r → ℝ
  apex : ℝ
  scale_nonneg : ∀ i, 0 ≤ scale i
  layer_unit : ∀ i, first i * first i + scale i * scale i = 1
  apex_unit : apex * apex = 1
  edge_eq : ∀ i j, LayerLink i j →
    first i * first j + (scale i * scale j) * (-b) = -ρ
  apex_eq : ∀ i : Fin r, i.val + 1 = r → first i * apex = -ρ

namespace SignedAmplitudes

variable {V D : Type*} {r : ℕ} {b ρ : ℝ} (p : SignedAmplitudes r b ρ)

/-- The index none in the output coordinate type is the single extra coordinate. -/
def extend (color : V → D → ℝ) : ConeVertex r V → Option D → ℝ
  | none, none => p.apex
  | none, some _ => 0
  | some (i, _), none => p.first i
  | some (i, x), some d => p.scale i * color x d

variable [Fintype D] (c : V → D → ℝ)

theorem layer_dot (i j : Fin r) (x y : V) :
    coordDot (p.extend c (some (i,x))) (p.extend c (some (j,y))) =
      p.first i * p.first j + (p.scale i * p.scale j) * coordDot (c x) (c y) := by
  classical
  unfold coordDot
  rw [Fintype.sum_option]
  simp only [extend]
  rw [Finset.mul_sum]
  apply congrArg (fun z : ℝ => p.first i * p.first j + z)
  apply Finset.sum_congr rfl
  intro d _
  ring

theorem unit_lift (hu : ∀ x, coordDot (c x) (c x) = 1)
    (u : ConeVertex r V) : coordDot (p.extend c u) (p.extend c u) = 1 := by
  classical
  rcases u with _ | ⟨i, x⟩
  · simpa [coordDot, Fintype.sum_option, extend] using p.apex_unit
  · rw [p.layer_dot c i i x x, hu x, mul_one]
    exact p.layer_unit i

private theorem edge_lift_aux {G : SimpleGraph V} (rel : ℝ → ℝ → Prop)
    (hrefl : rel (-ρ) (-ρ))
    (hstep : ∀ i j x y, LayerLink i j → G.Adj x y →
      rel (p.first i * p.first j + (p.scale i * p.scale j) * coordDot (c x) (c y)) (-ρ))
    {u v : ConeVertex r V} (e : (generalizedGraph r G).Adj u v) :
    rel (coordDot (p.extend c u) (p.extend c v)) (-ρ) := by
  classical
  rcases u with _ | ⟨i, x⟩ <;> rcases v with _ | ⟨j, y⟩
  · exact False.elim e
  · have h := p.apex_eq j e
    simpa [coordDot, Fintype.sum_option, extend, mul_comm p.apex, h] using hrefl
  · have h := p.apex_eq i e
    simpa [coordDot, Fintype.sum_option, extend, h] using hrefl
  · rw [p.layer_dot]
    exact hstep i j x y e.1 e.2

/-- In a strict coloring all three edge types attain exactly the target value. -/
theorem strict_edge_lift {G : SimpleGraph V}
    (hc : ∀ x y, G.Adj x y → coordDot (c x) (c y) = -b)
    {u v : ConeVertex r V} (e : (generalizedGraph r G).Adj u v) :
    coordDot (p.extend c u) (p.extend c v) = -ρ := by
  apply p.edge_lift_aux c (· = ·) rfl _ e
  intro i j x y ij xy
  rw [hc x y xy]
  exact p.edge_eq i j ij

/-- With inequality on edges, the nonnegative product of the two scales
preserves the direction of the bound in each layer-to-layer edge. -/
theorem weak_edge_lift {G : SimpleGraph V}
    (hc : ∀ x y, G.Adj x y → coordDot (c x) (c y) ≤ -b)
    {u v : ConeVertex r V} (e : (generalizedGraph r G).Adj u v) :
    coordDot (p.extend c u) (p.extend c v) ≤ -ρ := by
  apply p.edge_lift_aux c (· ≤ ·) le_rfl _ e
  intro i j x y ij xy
  calc
    _ ≤ p.first i * p.first j + (p.scale i * p.scale j) * (-b) :=
      add_le_add (le_refl _) (mul_le_mul_of_nonneg_left (hc x y xy)
        (mul_nonneg (p.scale_nonneg i) (p.scale_nonneg j)))
    _ = -ρ := p.edge_eq i j ij

end SignedAmplitudes
end MycielskiTheta

