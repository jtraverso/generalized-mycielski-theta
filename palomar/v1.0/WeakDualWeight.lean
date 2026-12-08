module

public import WeakDualSeparation
import all WeakDualSeparation
public import Duality
import all Duality

@[expose] public section

noncomputable section
open Finset Matrix
open scoped BigOperators Matrix MatrixOrder
namespace MycielskiTheta

variable {V : Type*} [Fintype V]

/-- A normalized coloring is not needed to define the dual edge multipliers.
They are nonnegative and vanish off the active edge constraints. -/
structure WeakDualWeight (G : SimpleGraph V) (b : ℝ) (U : Matrix V V ℝ) where
  X : Matrix V V ℝ
  psd : X.PosSemidef
  nonneg : ∀ i j, 0 ≤ X i j
  outside : ∀ i j, i ≠ j → ¬ G.Adj i j → X i j = 0
  active : ∀ i j, G.Adj i j → X i j * U i j = -b * X i j
  positive : 0 < ∑ i, ∑ j, X i j
  orthogonal : (∑ i, ∑ j, X i j * U i j) = 0

def weakRead (G : SimpleGraph V) : Matrix V V ℝ →ₗ[ℝ] (V × V → ℝ) := by
  classical
  exact { toFun := fun X ij => if ij.1=ij.2 ∨ G.Adj ij.1 ij.2 then X ij.1 ij.2 else 0
          map_add' := by intro X Y; ext ij; by_cases e : ij.1=ij.2 ∨ G.Adj ij.1 ij.2 <;> simp [e]
          map_smul' := by intro a X; ext ij; by_cases e : ij.1=ij.2 ∨ G.Adj ij.1 ij.2 <;> simp [e] }

def weakBox (G : SimpleGraph V) (b : ℝ) (ij : V × V) : ℝ := by
  classical
  exact if G.Adj ij.1 ij.2 then -b else 1

private theorem sum_symmetrize (w f : V × V → ℝ) (hf : ∀ i j, f (i,j) = f (j,i)) :
    (∑ z, ((w z + w z.swap)/2) * f z) = ∑ z, w z*f z := by
  have flip : (∑ z : V × V, w z.swap * f z) = ∑ z, w z * f z := by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro i _
    change w (j,i)*f (i,j) = w (j,i)*f (j,i)
    rw [hf i j]
  calc
    _ = (∑ z, (2:ℝ)⁻¹*(w z*f z+w z.swap*f z)) := by
      apply Finset.sum_congr rfl
      intro z _
      ring
    _ = _ := by rw [← Finset.mul_sum,Finset.sum_add_distrib,flip]; ring

/-- Separating the PSD cone from the strictly improved box gives a PSD matrix
of nonnegative multipliers supported on the diagonal and tight edges. -/
theorem exists_weak_dual_weight (G : SimpleGraph V) (b : ℝ) (U : Matrix V V ℝ)
    (hU : U.PosSemidef) (unitU : ∀ i, U i i = 1)
    (edgeU : ∀ i j, G.Adj i j → U i j ≤ -b)
    (outside : ∀ Z : Matrix V V ℝ, Z.PosSemidef → ¬ ∀ ij, weakRead G Z ij < weakBox G b ij) :
    Nonempty (WeakDualWeight G b U) := by
  classical
  let L := weakRead G
  let p := weakBox G b
  let C : Set (V × V → ℝ) := L '' {Z | Z.PosSemidef}
  have cv : Convex ℝ {Z : Matrix V V ℝ | Z.PosSemidef} := by
    intro Z hZ Y hY a c ha hc h
    exact (hZ.smul ha).add (hY.smul hc)
  have cz : 0 ∈ C := ⟨0,Matrix.PosSemidef.zero,map_zero _⟩
  have sc (z) (hz : z ∈ C) (a : ℝ) (ha : 0 ≤ a) : a • z ∈ C := by
    obtain ⟨Z,hZ,rfl⟩ := hz
    exact ⟨a • Z,hZ.smul ha,map_smul _ _ _⟩
  obtain ⟨w,hw,hs,ht,hcone⟩ := separate_coordinate_cone C (cv.linear_image L) cz sc p
    (by rintro z ⟨Z,hZ,rfl⟩; exact outside Z hZ)
  let W (z : V × V) : ℝ := (w z + w z.swap)/2
  have Wn (z) : 0 ≤ W z := div_nonneg (add_nonneg (hw z) (hw z.swap)) (by norm_num)
  have Ws (i j : V) : W (i,j)=W (j,i) := by dsimp [W]; ring
  have Wbox : (∑ z, W z*p z) ≤ 0 := by
    rw [show (∑ z,W z*p z) = ∑ z,w z*p z from sum_symmetrize w p (by
      intro i j; by_cases e : G.Adj i j
      · simp [p,weakBox,e,e.symm]
      · have e' : ¬ G.Adj j i := fun h => e h.symm
        simp [p,weakBox,e,e'])]
    exact ht
  have Wcone (Z : Matrix V V ℝ) (hZ : Z.PosSemidef) : 0 ≤ ∑ z, W z * L Z z := by
    rw [show (∑ z,W z*L Z z) = ∑ z,w z*L Z z from sum_symmetrize w _ (by
      intro i j
      have hij : Z i j = Z j i := by simpa using hZ.isHermitian.apply j i
      by_cases e : i=j
      · subst j; rfl
      · have e' : j ≠ i := Ne.symm e
        by_cases a : G.Adj i j
        · simpa [L,weakRead,e,e',a,a.symm] using hij
        · have a' : ¬G.Adj j i := fun h => a h.symm
          simp [L,weakRead,e,e',a,a'])]
    exact hcone _ ⟨Z,hZ,rfl⟩
  have boxU (z : V × V) : L U z ≤ p z := by
    obtain ⟨i,j⟩ := z
    by_cases e : i=j
    · subst j; simp [L,weakRead,p,weakBox,unitU]
    · by_cases h : G.Adj i j
      · simpa [L,weakRead,p,weakBox,e,h] using edgeU i j h
      · simp [L,weakRead,p,weakBox,e,h]
  have diff (z) : 0 ≤ W z*p z-W z*L U z := sub_nonneg.mpr (mul_le_mul_of_nonneg_left (boxU z) (Wn z))
  have zdiff : (∑ z, (W z*p z-W z*L U z)) = 0 := by
    apply le_antisymm _ (Finset.sum_nonneg fun z _ => diff z)
    rw [Finset.sum_sub_distrib]
    linarith only [Wbox,Wcone U hU]
  have eqterm (z) : W z*p z = W z*L U z := sub_eq_zero.mp
    ((Finset.sum_eq_zero_iff_of_nonneg (fun j _ => diff j)).1 zdiff z (Finset.mem_univ _))
  have zeroW (i j : V) (e : i ≠ j) (a : ¬G.Adj i j) : W (i,j)=0 := by
    simpa [p,weakBox,L,weakRead,e,a] using eqterm (i,j)
  have eval (Z : Matrix V V ℝ) :
      (∑ z, W z * L Z z) = ∑ i, ∑ j, W (i,j) * Z i j := by
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    by_cases e : i=j ∨ G.Adj i j
    · simp [L,weakRead,e]
    · simp [L,weakRead,e,zeroW i j (fun h => e (Or.inl h)) (fun h => e (Or.inr h))]
  let X : Matrix V V ℝ := fun i j => W (i,j)
  have hX : X.PosSemidef := by
    apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    · apply Matrix.IsHermitian.ext
      intro i j
      change star (W (j,i)) = W (i,j)
      simpa using Ws j i
    · intro y
      rw [star_trivial, ← LovaszTheta.pairing_vecMulVec]
      have isP : (Matrix.vecMulVec y y).PosSemidef := by simpa using Matrix.posSemidef_vecMulVec_self_star y
      simpa only [eval,LovaszTheta.pairing,X] using Wcone _ isP
  refine ⟨⟨X,hX,fun i j => Wn (i,j),zeroW,?_,?_,?_⟩⟩
  · intro i j a
    have h := eqterm (i,j)
    simpa [p,weakBox,L,weakRead,a,X,mul_comm] using h.symm
  · have h := sum_symmetrize w (fun _ => (1:ℝ)) (fun _ _ => rfl)
    simp only [mul_one] at h
    change 0 < ∑ i, ∑ j, W (i,j)
    have hp : 0 < ∑ z, W z := lt_of_lt_of_eq hs h.symm
    simpa only [Fintype.sum_prod_type] using hp
  · change (∑ i, ∑ j, W (i,j)*U i j)=0
    rw [← eval U]
    apply le_antisymm _ (Wcone U hU)
    simpa only [eqterm] using Wbox

end MycielskiTheta
