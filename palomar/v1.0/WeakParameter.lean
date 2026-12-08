module

public import Universal
import all Universal

@[expose] public section

noncomputable section
open Matrix Set
open scoped BigOperators Matrix
namespace MycielskiTheta

variable {V : Type*} [Fintype V]

/-- A weak vector coloring, represented by its Gram matrix. -/
def WeakGram (G : SimpleGraph V) (s : ℝ) (U : Matrix V V ℝ) : Prop :=
  U.PosSemidef ∧ (∀ i, U i i = 1) ∧ ∀ i j, G.Adj i j → U i j ≤ -s

def weakSlope (G : SimpleGraph V) : ℝ := sSup {s : ℝ | ∃ U, WeakGram G s U}

/-- Vector chromatic number in the unit-vector convention, with value one on
edgeless graphs. On a graph with an edge the optimal slope is attained. -/
def vectorChromatic (G : SimpleGraph V) : ℝ := by
  classical
  exact if ∃ i j, G.Adj i j then 1+1/weakSlope G else 1

theorem weakGram_slope_le_one {G : SimpleGraph V} {a b : V} (e : G.Adj a b)
    {s : ℝ} {U : Matrix V V ℝ} (h : WeakGram G s U) : s ≤ 1 := by
  have hlow := (block_entry_bounds h.1 a b).1
  rw [h.2.1,h.2.1,Real.sqrt_one,mul_one] at hlow
  linarith only [hlow,h.2.2 a b e]

private theorem positive_weak_gram (G : SimpleGraph V) {a b : V} (e : G.Adj a b) :
    ∃ s : ℝ, 0 < s ∧ ∃ U, WeakGram G s U := by
  letI : Nonempty V := ⟨a⟩
  let k := LovaszTheta.theta Gᶜ-1
  have hk : 0 < k := by have := two_le_theta_compl_of_edge G e; dsimp [k]; linarith
  obtain ⟨U,hU,diag,ed⟩ := gram_at_threshold G k hk (by dsimp [k]; linarith)
  exact ⟨1/k,by positivity,U,hU,diag,fun i j h => (ed i j h).le⟩

private theorem compact_weak_grams (G : SimpleGraph V) :
    IsCompact {p : ℝ × Matrix V V ℝ | p.1 ∈ Icc (0:ℝ) 1 ∧ WeakGram G p.1 p.2} := by
  let box := Set.pi univ (fun _ : V => Set.pi univ (fun _ : V => Icc (-1:ℝ) 1))
  have hbox : IsCompact box := isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  have closed : IsClosed {p : ℝ × Matrix V V ℝ | p.1 ∈ Icc (0:ℝ) 1 ∧ WeakGram G p.1 p.2} := by
    simp only [WeakGram,Set.setOf_and,Set.setOf_forall]
    refine IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_ ?_))
    · exact isClosed_Icc.preimage (continuous_fst (X := ℝ) (Y := Matrix V V ℝ))
    · exact (isClosed_setOfPred_posSemidef (n := V) (R := ℝ)).preimage
        (continuous_snd (X := ℝ) (Y := Matrix V V ℝ))
    · exact isClosed_iInter fun i => isClosed_eq (continuous_snd.matrix_elem i i) continuous_const
    · exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
        isClosed_le (continuous_snd.matrix_elem i j) continuous_fst.neg
  refine ((isCompact_Icc : IsCompact (Icc (0:ℝ) 1)).prod hbox).of_isClosed_subset closed ?_
  intro p hp
  refine ⟨hp.1, fun i _ j _ => ?_⟩
  change -(1:ℝ) ≤ p.2 i j ∧ p.2 i j ≤ 1
  simpa only [hp.2.2.1,Real.sqrt_one,mul_one] using block_entry_bounds hp.2.1 i j

theorem weakSlope_greatest (G : SimpleGraph V) {a b : V} (edge : G.Adj a b) :
    IsGreatest {s : ℝ | ∃ U, WeakGram G s U} (weakSlope G) := by
  obtain ⟨s,hs,U,hU⟩ := positive_weak_gram G edge
  let S := {p : ℝ × Matrix V V ℝ | p.1 ∈ Icc (0:ℝ) 1 ∧ WeakGram G p.1 p.2}
  have ne : S.Nonempty := ⟨(s,U),⟨hs.le,weakGram_slope_le_one edge hU⟩,hU⟩
  obtain ⟨p,hp,hm⟩ := (compact_weak_grams G).exists_isMaxOn ne continuous_fst.continuousOn
  have greatest : IsGreatest {s : ℝ | ∃ U, WeakGram G s U} p.1 := by
    refine ⟨⟨p.2,hp.2⟩,?_⟩
    rintro u ⟨Y,hY⟩
    by_cases h0 : 0 ≤ u
    · exact hm (show (u,Y) ∈ S from ⟨⟨h0,weakGram_slope_le_one edge hY⟩,hY⟩)
    · exact (le_of_not_ge h0).trans hp.1.1
  have heq : weakSlope G = p.1 := greatest.csSup_eq
  exact heq.symm ▸ greatest

theorem weakSlope_pos (G : SimpleGraph V) {a b : V} (e : G.Adj a b) : 0 < weakSlope G := by
  obtain ⟨s,hs,U,hU⟩ := positive_weak_gram G e
  exact hs.trans_le ((weakSlope_greatest G e).2 ⟨U,hU⟩)

theorem vectorChromatic_of_edge (G : SimpleGraph V) {a b : V} (e : G.Adj a b) :
    vectorChromatic G = 1+1/weakSlope G := by
  classical
  simp [vectorChromatic,show ∃ i j, G.Adj i j from ⟨a,b,e⟩]

/-- Equivalence with the usual minimum coloring parameter t>1 on a graph
with an edge. In particular the infimum is realized by unit vectors. -/
theorem vectorChromatic_isLeast {G : SimpleGraph V} {a b : V} (edge : G.Adj a b) :
    IsLeast {t : ℝ | 1 < t ∧ ∃ U, WeakGram G (1/(t-1)) U} (vectorChromatic G) := by
  have h := weakSlope_greatest G edge
  have hp := weakSlope_pos G edge
  rw [vectorChromatic_of_edge G edge]
  constructor
  · refine ⟨lt_add_of_pos_right _ (div_pos one_pos hp), ?_⟩
    rw [add_sub_cancel_left,one_div,one_div,inv_inv]
    exact h.1
  · rintro t ⟨ht,U,hU⟩
    have hs := h.2 (show 1/(t-1) ∈ {s : ℝ | ∃ X, WeakGram G s X} from ⟨U,hU⟩)
    have hm := (div_le_iff₀ (sub_pos.mpr ht)).1 hs
    have hh : 1/weakSlope G ≤ t-1 :=
      (div_le_iff₀ hp).2 (by simpa only [mul_comm] using hm)
    linarith

end MycielskiTheta
