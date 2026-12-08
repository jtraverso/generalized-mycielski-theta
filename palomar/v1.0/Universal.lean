module

public import Duality
import all Duality
public import ConeBlocks
import all ConeBlocks
public import EdgeBound
import all EdgeBound

@[expose] public section

/-! Every positive height preserves the complementary-theta order. The
transfer compares actual graph SDP optima and uses the same pair of layer
matrices on a second vertex set. -/

noncomputable section
open Matrix Finset
open scoped BigOperators Matrix MatrixOrder

namespace MycielskiTheta

variable {V W : Type*} [Fintype V] [Fintype W] [Nonempty V] [Nonempty W]

theorem gram_at_threshold (G : SimpleGraph V) (k : ℝ) (hk : 0 < k)
    (ht : LovaszTheta.theta Gᶜ ≤ k+1) :
    ∃ U : Matrix V V ℝ, U.PosSemidef ∧ (∀ i, U i i = 1) ∧
       ∀ i j, G.Adj i j → U i j = -(1/k) := by
  classical
  obtain ⟨Y,hY,hZ⟩ := LovaszTheta.exists_dual_certificate Gᶜ
  let t := LovaszTheta.theta Gᶜ
  let X := t • (1 : Matrix V V ℝ) - LovaszTheta.allOnes + Y
  let U := k⁻¹ • (X + ((k+1)-t) • (1 : Matrix V V ℝ))
  have hgap : 0 ≤ (k+1)-t := sub_nonneg.mpr ht
  refine ⟨U, (hZ.add (Matrix.PosSemidef.one.smul hgap)).smul (inv_nonneg.mpr hk.le), ?_, ?_⟩
  · intro i
    simp [U,X,LovaszTheta.allOnes,hY i i Gᶜ.irrefl, hk.ne']
    <;> field_simp [hk.ne'] <;> ring
  · intro i j hij
    have hn : ¬ Gᶜ.Adj i j := fun e => ((SimpleGraph.compl_adj G i j).1 e).2 hij
    simp [U,X,LovaszTheta.allOnes,hY i j hn, Matrix.one_apply,hij.ne,one_div]

/-- Transfer the compressed blocks to the cone on any graph with a base
strict Gram matrix, allowing different layer and base vertex dimensions. -/
theorem ConeBlocks.toConeColor {r : ℕ} {b s : ℝ} (p : ConeBlocks r b s)
    (G : SimpleGraph V) (U : Matrix V V ℝ) (hU : U.PosSemidef)
    (unitU : ∀ i, U i i = 1) (edgeU : ∀ i j, G.Adj i j → U i j = -b) :
    ∃ c : ConeVertex r V → ConeVertex r V → ℝ,
      (∀ i, coordDot (c i) (c i) = 1) ∧
      ∀ i j, (generalizedGraph r G).Adj i j → coordDot (c i) (c j) = -s := by
  classical
  let layer : ConeVertex r V → Option (Fin r) := Option.map Prod.fst
  let vertex : ConeVertex r V → V := fun u => u.elim (Classical.choice ‹Nonempty V›) Prod.snd
  let K := p.A.submatrix layer layer +
    (p.B.submatrix layer layer).hadamard (U.submatrix vertex vertex)
  have hK := (p.psdA.submatrix layer).add ((p.psdB.submatrix layer).hadamard (hU.submatrix vertex))
  obtain ⟨c,hc⟩ := exists_coords_of_posSemidef K hK
  have hentry i j : K i j = p.A (layer i) (layer j) + p.B (layer i) (layer j) *
      U (vertex i) (vertex j) := rfl
  refine ⟨c,?_,?_⟩
  · intro i
    rw [hc,hentry,unitU,mul_one]
    exact p.unit _
  · rintro (_ | ⟨i,x⟩) (_ | ⟨j,y⟩) he
    · exact False.elim he
    · have hA : p.A none (some j) = p.A (some j) none := by simpa using p.psdA.isHermitian.apply (some j) none
      have hB : p.B none (some j) = p.B (some j) none := by simpa using p.psdB.isHermitian.apply (some j) none
      rw [hc,hentry]
      change p.A none (some j) + p.B none (some j) * _ = -s
      rw [hA,hB,p.apex_zero,p.apex j he,zero_mul,add_zero]
    · rw [hc,hentry]
      change p.A (some i) none + p.B (some i) none * _ = -s
      rw [p.apex_zero,p.apex i he,zero_mul,add_zero]
    · rw [hc,hentry]
      change p.A (some i) (some j) + p.B (some i) (some j) * U x y = -s
      rw [edgeU x y he.2]
      linarith only [p.link i j he.1]

/-- For every positive height, the cone is monotone for the actual
complementary-theta SDP, across arbitrary finite nonempty vertex types. -/
theorem cone_theta_mono (G : SimpleGraph V) (H : SimpleGraph W)
    {r : ℕ} (hr : 0 < r) (hle : LovaszTheta.theta Gᶜ ≤ LovaszTheta.theta Hᶜ) :
    LovaszTheta.theta (generalizedGraph r G)ᶜ ≤ LovaszTheta.theta (generalizedGraph r H)ᶜ := by
  classical
  by_cases hG : ∃ i j, G.Adj i j
  · obtain ⟨i,j,hij⟩ := hG
    let k := LovaszTheta.theta Hᶜ - 1
    let l := LovaszTheta.theta (generalizedGraph r H)ᶜ - 1
    have hk : 0 < k := by dsimp [k]; linarith only [two_le_theta_compl_of_edge G hij,hle]
    have hl : 0 < l := by dsimp [l]; linarith only [two_le_theta_compl_cone H hr]
    have htk : LovaszTheta.theta Hᶜ = k+1 := by dsimp [k]; ring
    have htl : LovaszTheta.theta (generalizedGraph r H)ᶜ = l+1 := by dsimp [l]; ring
    obtain ⟨pair⟩ := exists_theta_kernel H k hk htk
    obtain ⟨d,du,de⟩ := theta_strict_vectors (generalizedGraph r H) l hl htl
    obtain ⟨U,uP,uu,ue⟩ := gram_at_threshold G k hk (hle.trans_eq htk)
    let blocks := pair.toBlocks r (1/l) d du de
    obtain ⟨c,cu,ce⟩ := blocks.toConeColor G U uP uu ue
    have h := theta_le_of_strict_vectors (generalizedGraph r G) (1/l) (by positivity) c cu ce
    rw [htl]
    simpa [one_div,add_comm] using h
  · have hn : ∀ i j, ¬ G.Adj i j := by
      intro i j hij
      exact hG ⟨i,j,hij⟩
    rw [theta_compl_cone_of_no_edges G hn hr]
    exact two_le_theta_compl_cone H hr

/-- Equal complementary theta implies equal complementary theta after any
positive-height generalized Mycielski construction. -/
theorem cone_theta_congr (G : SimpleGraph V) (H : SimpleGraph W)
    {r : ℕ} (hr : 0 < r) (heq : LovaszTheta.theta Gᶜ = LovaszTheta.theta Hᶜ) :
    LovaszTheta.theta (generalizedGraph r G)ᶜ = LovaszTheta.theta (generalizedGraph r H)ᶜ :=
  le_antisymm (cone_theta_mono G H hr heq.le) (cone_theta_mono H G hr heq.ge)

/-- Positive-height generalized Mycielski constructions act by a monotone
function on the set of attained complementary Lovász theta values. -/
theorem exists_monotone_theta_transform {r : ℕ} (hr : 0 < r) :
    ∃ F : Set.range (fun G : FinGraph => LovaszTheta.theta G.graphᶜ) → ℝ,
      Monotone F ∧ ∀ G : FinGraph, LovaszTheta.theta (generalizedGraph r G.graph)ᶜ =
        F ⟨LovaszTheta.theta G.graphᶜ, ⟨G,rfl⟩⟩ := by
  classical
  let val (G : FinGraph) := LovaszTheta.theta G.graphᶜ
  let repr (s : Set.range val) : FinGraph := Classical.choose s.property
  have spec (s : Set.range val) : val (repr s) = s.val := Classical.choose_spec s.property
  refine ⟨fun s => LovaszTheta.theta (generalizedGraph r (repr s).graph)ᶜ, ?_, ?_⟩
  · intro s t h
    apply cone_theta_mono _ _ hr
    change val (repr s) ≤ val (repr t)
    rw [spec, spec]
    exact h
  · intro G
    apply cone_theta_congr _ _ hr
    exact (spec ⟨val G, ⟨G,rfl⟩⟩).symm

end MycielskiTheta
