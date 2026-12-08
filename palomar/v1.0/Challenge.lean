module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Tactic

@[expose] public section

/-! The generalized Mycielski cone and its action on complementary Lovász theta. -/
namespace MycielskiTheta
/-- `none` is the apex and `some (i,x)` is vertex `x` in layer `i`. -/
abbrev ConeVertex (r : ℕ) (V : Type*) := Option (Fin r × V)

/-- A base edge can occur within layer zero, or between consecutive layers. -/
def LayerLink {r : ℕ} (i j : Fin r) : Prop :=
  (i.val = 0 ∧ j.val = 0) ∨ i.val + 1 = j.val ∨ j.val + 1 = i.val

/-- Adjacency of the generalized Mycielski construction. -/
def coneAdj {V : Type*} (r : ℕ) (G : SimpleGraph V) : ConeVertex r V → ConeVertex r V → Prop
  | none, none => False
  | none, some (j, _) => j.val + 1 = r
  | some (i, _), none => i.val + 1 = r
  | some (i, x), some (j, y) => LayerLink i j ∧ G.Adj x y

/-- The `r`-level cone (the ordinary Mycielskian has `r = 2`). -/
def generalizedGraph {V : Type*} (r : ℕ) (G : SimpleGraph V) : SimpleGraph (ConeVertex r V) where
  Adj := coneAdj r G
  symm := ⟨by
    rintro (_ | ⟨i, x⟩) (_ | ⟨j, y⟩) h
    · exact h
    · exact h
    · exact h
    · obtain ⟨hl, hg⟩ := h
      refine ⟨?_, G.adj_symm hg⟩
      rcases hl with ⟨h₁, h₂⟩ | h | h
      · exact Or.inl ⟨h₂, h₁⟩
      · exact Or.inr (Or.inr h)
      · exact Or.inr (Or.inl h)⟩
  loopless := ⟨by
    rintro (_ | ⟨i, x⟩) h
    · exact h
    · exact G.loopless.irrefl x h.2⟩


end MycielskiTheta

namespace MycielskiRegistry
open scoped BigOperators
open MycielskiTheta

/-- The real trace-one primal semidefinite program, with zeros on edges. -/
noncomputable def thetaValue {V : Type*} [Fintype V] (G : SimpleGraph V) : ℝ :=
  sSup ((fun X : Matrix V V ℝ => ∑ i, ∑ j, X i j) ''
    {X : Matrix V V ℝ | X.PosSemidef ∧ X.trace = 1 ∧ ∀ i j, G.Adj i j → X i j = 0})

variable {V W : Type*} [Fintype V] [Fintype W] [Nonempty V] [Nonempty W]

theorem cone_theta_mono (G : SimpleGraph V) (H : SimpleGraph W)
    {r : ℕ} (hr : 0 < r) (hle : thetaValue Gᶜ ≤ thetaValue Hᶜ) :
    thetaValue (generalizedGraph r G)ᶜ ≤ thetaValue (generalizedGraph r H)ᶜ := by sorry

theorem cone_theta_congr (G : SimpleGraph V) (H : SimpleGraph W)
    {r : ℕ} (hr : 0 < r) (heq : thetaValue Gᶜ = thetaValue Hᶜ) :
    thetaValue (generalizedGraph r G)ᶜ = thetaValue (generalizedGraph r H)ᶜ := by sorry

end MycielskiRegistry
