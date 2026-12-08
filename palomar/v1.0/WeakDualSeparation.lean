module

public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Tactic

@[expose] public section

noncomputable section
open Finset Set
open scoped BigOperators
namespace MycielskiTheta

private lemma mul_bounded_from_below {a u : ℝ} (h : ∀ t : ℝ, 0 ≤ t → u ≤ t*a) : 0 ≤ a := by
  by_contra! ha
  have h0 := h 0 le_rfl
  have h' := h ((u-1)/a)
    (by rw [div_eq_mul_inv]; exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (inv_nonpos.mpr ha.le))
  rw [div_mul_cancel₀ _ ha.ne] at h'
  linarith

/-- A strictly infeasible system of coordinate inequalities on a convex cone
has a nonzero nonnegative separating weight. No strict feasibility assumption
or closure assumption is needed on the cone. -/
theorem separate_coordinate_cone {I : Type*} [Fintype I]
    (C : Set (I → ℝ)) (conv : Convex ℝ C) (zero_mem : 0 ∈ C)
    (scale : ∀ z ∈ C, ∀ t : ℝ, 0 ≤ t → t • z ∈ C)
    (p : I → ℝ) (outside : ∀ z ∈ C, ¬ ∀ i, z i < p i) :
    ∃ w : I → ℝ, (∀ i, 0 ≤ w i) ∧ 0 < ∑ i, w i ∧
      (∑ i, w i * p i) ≤ 0 ∧ ∀ z ∈ C, 0 ≤ ∑ i, w i * z i := by
  classical
  let B : Set (I → ℝ) := {z | ∀ i, z i < p i}
  have hopen : IsOpen B := by
    have hB : B = ⋂ i, {z : I → ℝ | z i < p i} := by ext z; simp [B]
    rw [hB]
    exact isOpen_iInter_of_finite fun i => isOpen_lt (continuous_apply i) continuous_const
  have hconv : Convex ℝ B := by
    intro x hx y hy a b ha hb hab i
    change a*x i+b*y i < p i
    rcases ha.eq_or_lt with h | h
    · subst a
      have hb' : b=1 := by linarith
      simpa [hb'] using hy i
    · have h₁ := mul_lt_mul_of_pos_left (hx i) h
      have h₂ := mul_le_mul_of_nonneg_left (hy i).le hb
      nlinarith only [h₁,h₂,congrArg (fun t:ℝ => t*p i) hab]
  have hdis : Disjoint B C := Set.disjoint_left.mpr fun x hx hc => outside x hc hx
  obtain ⟨f,u,hf,hC⟩ := geometric_hahn_banach_open hconv hopen conv hdis
  have hu : u ≤ 0 := by simpa using hC 0 zero_mem
  let w (i : I) := f (Pi.single i 1)
  have eval (x : I → ℝ) : f x = ∑ i, w i * x i := by
    have hx : x = ∑ i, x i • Pi.single i (1:ℝ) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hx]
    simp only [map_sum, map_smul, smul_eq_mul, w, mul_comm]
  let q : I → ℝ := fun i => p i - 1
  have hq : q ∈ B := by intro i; dsimp [q]; linarith
  have hw (i : I) : 0 ≤ w i := by
    apply mul_bounded_from_below (u := f q-u)
    intro t ht
    have hbox : q-t • (Pi.single i 1 : I → ℝ) ∈ B := by
      intro j
      have he : 0 ≤ (Pi.single i (1:ℝ) : I → ℝ) j := by
        by_cases h : i=j <;> simp [Pi.single_apply,h]
      change q j - t * _ < p j
      linarith only [hq j, mul_nonneg ht he]
    have h := hf _ hbox
    rw [map_sub,map_smul] at h
    change f q - t*w i < u at h
    linarith
  have hcone (z) (hz : z ∈ C) : 0 ≤ f z := by
    apply mul_bounded_from_below (u := u)
    intro t ht
    simpa using hC _ (scale z hz t ht)
  have hwp : f p ≤ u := by
    have hbox (t : ℝ) (ht : 0 < t) : f p - t * f (fun _ : I => (1:ℝ)) < u := by
      have hb : p-t • (fun _ : I => (1:ℝ)) ∈ B := by
        intro i; change p i-t*1 < p i; linarith
      simpa only [map_sub,map_smul,smul_eq_mul] using hf _ hb
    by_contra! h
    let a := f (fun _ : I => (1:ℝ))
    by_cases ha : 0 < a
    · have hx := hbox ((f p-u)/(2*a)) (by positivity)
      change f p-(f p-u)/(2*a)*a < u at hx
      have hid : (f p-u)/(2*a)*a = (f p-u)/2 := by field_simp <;> ring
      linarith only [hx,hid,h]
    · have hx := hbox 1 one_pos
      change f p-1*a < u at hx
      linarith
  refine ⟨w,hw,?_,(eval p ▸ hwp.trans hu),fun z hz => eval z ▸ hcone z hz⟩
  by_contra! hn
  have hsum : (∑ i, w i) = 0 := le_antisymm hn (Finset.sum_nonneg fun i _ => hw i)
  have allz : ∀ i, w i = 0 := fun i => (Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ => hw j)).1 hsum i (Finset.mem_univ _)
  have hneg := hf q hq
  rw [eval] at hneg
  simp only [allz,zero_mul,Finset.sum_const_zero] at hneg
  linarith

end MycielskiTheta
