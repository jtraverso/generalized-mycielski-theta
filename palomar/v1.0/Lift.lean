module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Lean.Elab.Tactic.RCases

@[expose] public section

/-!
# Layer lifting for the Cubitt–Mančinska–Roberson–Severini–Stahlke–Winter preorder

The cone has `r` copied layers followed by a single apex. The lift uses the same
Euclidean witness and dimension. This module proves preservation of the vector
relation; its identification with the complementary Lovász theta order is a
separate theorem (Cubitt et al., Theorem 6).
-/

namespace MycielskiTheta

open scoped BigOperators InnerProductSpace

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

/-- Real vector witnesses of Definition 2 of Cubitt et al. The common vector
is normalized, without changing the relation. Nonadjacency includes equality. -/
structure BWitness {V W : Type*} [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W)
    (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  common : E
  unit_common : ‖common‖ = 1
  entry : V → W → E
  row_sum : ∀ x, ∑ s, entry x s = common
  row_orth : ∀ x s t, s ≠ t → ⟪entry x s, entry x t⟫_ℝ = 0
  edge_orth : ∀ x y s t, G.Adj x y → ¬ H.Adj s t → ⟪entry x s, entry y t⟫_ℝ = 0

namespace BWitness

variable {V W E : Type*} [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] (h : BWitness G H E)

/-- Copy entries only on the matching layer, with a single common entry at
(apex,apex). All other entries vanish. -/
def liftEntry {r : ℕ} : ConeVertex r V → ConeVertex r W → E
  | none, none => h.common
  | some (i, x), some (j, s) => if j = i then h.entry x s else 0
  | _, _ => 0

/-- The layer-by-layer extension preserves every condition on a B-witness. -/
noncomputable def lift (r : ℕ) : BWitness (generalizedGraph r G) (generalizedGraph r H) E where
  common := h.common
  unit_common := h.unit_common
  entry := h.liftEntry
  row_sum := by
    classical
    rintro (_ | ⟨i, x⟩)
    · simp [liftEntry, Fintype.sum_prod_type]
    · rw [Fintype.sum_option, Fintype.sum_prod_type]
      simp only [liftEntry, zero_add]
      rw [Finset.sum_eq_single i]
      · simpa using h.row_sum x
      · intro j _ hji
        simp [hji]
      · simp
  row_orth := by
    rintro (_ | ⟨i, x⟩) a c hac
    · rcases a with _ | ⟨j, s⟩ <;> rcases c with _ | ⟨k, t⟩ <;> simp_all [liftEntry]
    · rcases a with _ | ⟨j, s⟩
      · simp [liftEntry]
      rcases c with _ | ⟨k, t⟩
      · simp [liftEntry]
      by_cases hj : j = i
      · subst j
        by_cases hk : k = i
        · subst k
          have hst : s ≠ t := fun e => hac (by rw [e])
          simpa [liftEntry] using h.row_orth x s t hst
        · simp [liftEntry, hk]
      · simp [liftEntry, hj]
  edge_orth := by
    rintro (_ | ⟨i, x⟩) (_ | ⟨k, y⟩) a c hed hnon
    · exact False.elim hed
    · rcases a with _ | ⟨j, s⟩
      · rcases c with _ | ⟨l, t⟩
        · simp [liftEntry]
        by_cases hl : l = k
        · subst l
          exact False.elim (hnon hed)
        · simp [liftEntry, hl]
      · simp [liftEntry]
    · rcases c with _ | ⟨l, t⟩
      · rcases a with _ | ⟨j, s⟩
        · simp [liftEntry]
        by_cases hj : j = i
        · subst j
          exact False.elim (hnon hed)
        · simp [liftEntry, hj]
      · simp [liftEntry]
    · rcases a with _ | ⟨j, s⟩
      · simp [liftEntry]
      rcases c with _ | ⟨l, t⟩
      · simp [liftEntry]
      by_cases hj : j = i
      · subst j
        by_cases hl : l = k
        · subst l
          have hh : ¬ H.Adj s t := fun hst => hnon ⟨hed.1, hst⟩
          simpa [liftEntry] using h.edge_orth x y s t hed.2 hh
        · simp [liftEntry, hl]
      · simp [liftEntry, hj]

end BWitness

/-- Existence of a finite-dimensional real B-witness. -/
def BRel {V W : Type*} [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W) : Prop :=
  ∃ d : ℕ, Nonempty (BWitness G H (EuclideanSpace ℝ (Fin d)))

/-- Generalized Mycielski preserves the B-relation, including the dimension of
any supplied witness. -/
theorem BRel.generalizedGraph {V W : Type*} [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (h : BRel G H) (r : ℕ) :
    BRel (MycielskiTheta.generalizedGraph r G) (MycielskiTheta.generalizedGraph r H) := by
  obtain ⟨d, ⟨h⟩⟩ := h
  exact ⟨d, ⟨h.lift r⟩⟩

/-- A bundled finite, nonempty graph so a single invariant can be evaluated on
graphs with different vertex types. -/
structure FinGraph where
  Vertex : Type
  [finiteVertex : Fintype Vertex]
  [inhabitedVertex : Nonempty Vertex]
  graph : SimpleGraph Vertex

attribute [instance] FinGraph.finiteVertex FinGraph.inhabitedVertex

/-- The cone on a bundled graph, retaining its canonical finite vertex type. -/
noncomputable def FinGraph.cone (G : FinGraph) (r : ℕ) : FinGraph where
  Vertex := ConeVertex r G.Vertex
  graph := generalizedGraph r G.graph

/-- A parameter characterized by the B-order induces a monotone function on
its attained values for every cone height. This isolates the analytic input
needed to specialize the result to complementary Lovász theta (Cubitt et al.,
Theorem 6). -/
theorem exists_monotone_cone_factor (param : FinGraph → ℝ)
    (characterize : ∀ G H : FinGraph, BRel G.graph H.graph ↔ param G ≤ param H) (r : ℕ) :
    ∃ F : Set.range param → ℝ, Monotone F ∧
      ∀ G : FinGraph, param (G.cone r) = F ⟨param G, ⟨G, rfl⟩⟩ := by
  classical
  have transfer {G H : FinGraph} (h : param G ≤ param H) :
      param (G.cone r) ≤ param (H.cone r) :=
    (characterize (G.cone r) (H.cone r)).1
      (BRel.generalizedGraph ((characterize G H).2 h) r)
  let repr (s : Set.range param) : FinGraph := Classical.choose s.property
  have repr_value (s : Set.range param) : param (repr s) = s.val :=
    Classical.choose_spec s.property
  refine ⟨fun s => param ((repr s).cone r), ?_, ?_⟩
  · intro s t hst
    apply transfer
    rw [repr_value s, repr_value t]
    exact hst
  · intro G
    have hval : param (repr ⟨param G, ⟨G, rfl⟩⟩) = param G := repr_value _
    exact le_antisymm (transfer hval.symm.le) (transfer hval.le)

end MycielskiTheta
