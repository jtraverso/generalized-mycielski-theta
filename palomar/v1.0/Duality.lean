module

public import Coloring
import all Coloring
public import SpectralPair
import all SpectralPair
public import LovaszTheta.Duality
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Tactic

@[expose] public section

/-! The graph parameter is the trace-one semidefinite Lovász theta number.
We specialize the primal and dual attainment theorems of LovaszTheta.Duality. -/

noncomputable section
open Matrix Finset
open scoped BigOperators Matrix MatrixOrder

namespace MycielskiTheta

variable {V D : Type*} [Fintype V] [Nonempty V]

private theorem standard_dual {k : ℝ} (G : SimpleGraph V) (ht : LovaszTheta.theta Gᶜ = k+1) :
    ∃ Z : Matrix V V ℝ, Z.PosSemidef ∧ (∀ i, Z i i = k) ∧
      ∀ i j, G.Adj i j → Z i j = -1 := by
  classical
  obtain ⟨Y, hY, hZ⟩ := LovaszTheta.exists_dual_certificate Gᶜ
  let Z := (k+1) • (1 : Matrix V V ℝ) - LovaszTheta.allOnes + Y
  refine ⟨Z, by simpa only [Z, ht] using hZ, ?_, ?_⟩
  · intro i
    simp [Z, LovaszTheta.allOnes, hY i i (Gᶜ.irrefl)]
  · intro i j hij
    have hn : ¬ Gᶜ.Adj i j := fun e => ((SimpleGraph.compl_adj G i j).1 e).2 hij
    simp [Z, LovaszTheta.allOnes, hY i j hn, Matrix.one_apply, hij.ne]

/-- Factor a positive semidefinite real matrix as the coordinate Gram matrix
of a family in dimension exactly the size of its index type. -/
theorem exists_coords_of_posSemidef (K : Matrix V V ℝ) (hK : K.PosSemidef) :
    ∃ f : V → V → ℝ, ∀ i j, coordDot (f i) (f j) = K i j := by
  classical
  obtain ⟨M, hM⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hK.nonneg
  refine ⟨fun i d => M d i, ?_⟩
  intro i j
  rw [hM]
  simp [coordDot, Matrix.mul_apply]

/-- A strict optimal vector coloring of the original graph is attained. -/
theorem theta_strict_vectors (G : SimpleGraph V) (k : ℝ) (hk : 0 < k)
    (ht : LovaszTheta.theta Gᶜ = k+1) :
    ∃ c : V → V → ℝ, (∀ i, coordDot (c i) (c i) = 1) ∧
      ∀ i j, G.Adj i j → coordDot (c i) (c j) = -(1/k) := by
  classical
  obtain ⟨Z, hZ, hdiag, hedge⟩ := standard_dual G ht
  obtain ⟨c, hc⟩ := exists_coords_of_posSemidef (k⁻¹ • Z) (hZ.smul (inv_nonneg.mpr hk.le))
  refine ⟨c, ?_, ?_⟩
  · intro i
    simp [hc, hdiag, hk.ne']
  · intro i j hij
    simp [hc, hedge i j hij, one_div]

/-- Any strict vector coloring bounds the ordinary complement-theta SDP. -/
theorem theta_le_of_strict_vectors [Fintype D] (G : SimpleGraph V) (s : ℝ) (hs : 0 < s)
    (c : V → D → ℝ) (hu : ∀ i, coordDot (c i) (c i) = 1)
    (he : ∀ i j, G.Adj i j → coordDot (c i) (c j) = -s) :
    LovaszTheta.theta Gᶜ ≤ 1+1/s := by
  classical
  let M : Matrix D V ℝ := fun d i => c i d
  let K := Mᴴ * M
  have hK : K.PosSemidef := Matrix.posSemidef_conjTranspose_mul_self M
  have hentry i j : K i j = coordDot (c i) (c j) := by
    change (∑ d, star (M d i) * M d j) = ∑ d, c i d * c j d
    simp [M]
  let B := (1+1/s) • (1 : Matrix V V ℝ) - s⁻¹ • K
  apply LovaszTheta.theta_le_of_majorant (B := B)
  · change ((1+1/s) • (1 : Matrix V V ℝ) - ((1+1/s) • 1 - s⁻¹ • K)).PosSemidef
    rw [sub_sub_cancel]
    exact hK.smul (inv_nonneg.mpr hs.le)
  · intro i j hn
    by_cases e : i = j
    · subst j
      simp [B, hentry, hu, one_div]
    · have hij : G.Adj i j := by
        by_contra h
        exact hn ((SimpleGraph.compl_adj G i j).2 ⟨e,h⟩)
      simp [B, hentry, he i j hij, Matrix.one_apply, e, hs.ne']

/-- From attained primal and dual optima construct the two positive kernels
directly by a Schur product. This avoids eigenvectors and division by diagonal
entries, so zero diagonal entries of an optimal primal are allowed. -/
theorem exists_theta_kernel [DecidableEq V] (G : SimpleGraph V) (k : ℝ) (hk : 0 < k)
    (ht : LovaszTheta.theta Gᶜ = k+1) : Nonempty (GraphPair G (1/k)) := by
  obtain ⟨X,hX,hobj⟩ := LovaszTheta.exists_theta_maximizer Gᶜ
  obtain ⟨Z,hZ,hd,he⟩ := standard_dual G ht
  have ht0 : 0 < k+1 := by linarith
  let P := (k+1)⁻¹ • X
  let Q := (k+1)⁻¹ • (X.hadamard Z)
  have hP : P.PosSemidef := hX.1.smul (inv_nonneg.mpr ht0.le)
  have hQ : Q.PosSemidef := (hX.1.hadamard hZ).smul (inv_nonneg.mpr ht0.le)
  have entryP (i j : V) : P i j = (k+1)⁻¹ * X i j := rfl
  have entryQ (i j : V) : Q i j = (k+1)⁻¹ * (X i j * Z i j) := rfl
  have hzero (i j : V) (hne : i ≠ j) (hn : ¬G.Adj i j) : X i j = 0 :=
    hX.2.2 i j ((SimpleGraph.compl_adj G i j).2 ⟨hne,hn⟩)
  have hD (i j : V) : P i j + Q i j = if i = j then X i i else 0 := by
    rw [entryP, entryQ]
    by_cases e : i = j
    · subst j
      simp [hd]
      field_simp [ht0.ne'] <;> ring
    · rw [if_neg e]
      by_cases a : G.Adj i j
      · rw [he _ _ a]; ring
      · simp [hzero i j e a]
  have hPsum : (∑ i, ∑ j, P i j) = 1 := by
    change LovaszTheta.objective ((k+1)⁻¹ • X) = 1
    rw [LovaszTheta.objective_smul,hobj,ht,inv_mul_cancel₀ ht0.ne']
  have hxtrace : (∑ i, X i i) = 1 := hX.2.1
  have hdiagSum : (∑ i, ∑ j, (P i j + Q i j)) = 1 := by
    simpa [hD] using hxtrace
  have hQsum : (∑ i, ∑ j, Q i j) = 0 := by
    simp only [Finset.sum_add_distrib, hPsum] at hdiagSum
    linarith
  have hrows : Q *ᵥ (fun _ => (1 : ℝ)) = 0 :=
    hQ.dotProduct_mulVec_zero_iff.mp (by simpa [Matrix.mulVec,dotProduct] using hQsum)
  refine ⟨⟨P,Q,fun i => X i i,hP,hQ,hD,hxtrace,?_,?_,?_⟩⟩
  · intro i j h
    rw [entryP,entryQ]
    by_cases e : i = j
    · subst j
      rw [hd]
      field_simp [ht0.ne',hk.ne'] <;> ring
    · simp [hzero i j e h]
  · simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, hPsum,hQsum,mul_zero,sub_zero]
  · intro i
    simpa [Matrix.mulVec,dotProduct] using congrFun hrows i

end MycielskiTheta
