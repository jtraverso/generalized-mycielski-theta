module

public import ScalarDomain
import all ScalarDomain
public import Attainment
import all Attainment
public import GeneralUnique
import all GeneralUnique
public import StrictGrowth
import all StrictGrowth

@[expose] public section

noncomputable section
namespace MycielskiTheta
open GeneralizedMycielski.ThreeLayerPolynomial

/-- Strict growth holds throughout the real domain of the scalar program. -/
theorem coneTransform_strict {t : ℝ} (ht : 2 ≤ t) {r : ℕ} (hr : 0 < r) :
    t < coneTransform r t := by
  let b := 1/(t-1)
  have hd : 0 < t-1 := by linarith
  have hb : 0 < b := div_pos one_pos hd
  have hb1 : b ≤ 1 := (div_le_one hd).2 (by linarith)
  obtain ⟨⟨hs,⟨p⟩⟩,_⟩ := real_scalar_optimum hr hb hb1
  have hl := (p.toBlocks hs.le).target_lt_base hr hb
  rw [coneTransform,if_neg (by linarith : t ≠ 1)]
  have hv := (lt_div_iff₀ hd).1 hl
  have hn := (lt_div_iff₀ hs).2 (by simpa only [mul_comm] using hv)
  linarith

private def SaturatedThree.toPath {b s : ℝ} (p : SaturatedThree b s) (hs : 0 ≤ s) :
    ScalarConePath 3 b s := by
  let x : ℕ → ℝ | 0 => p.x₀ | 1 => p.x₁ | 2 => s | _ => 1
  let a : ℕ → ℝ | 0 => p.a₀ | 1 => p.a₁ | 2 => p.a₂ | _ => 0
  refine ⟨x,a,?_,?_,?_,p.base,rfl,rfl,?_⟩
  · intro i hi; interval_cases i <;> first | exact p.nonneg_x₀ | exact p.nonneg_x₁ | exact hs | exact zero_le_one
  · intro i hi; interval_cases i <;> first | exact p.nonneg_a₀ | exact p.nonneg_a₁ | exact p.nonneg_a₂ | exact le_rfl
  · intro i hi; interval_cases i <;> first | exact p.unit₀ | exact p.unit₁ | exact p.unit₂ | norm_num [x,a]
  · intro i hi; interval_cases i <;> first | exact p.step₀.ge | exact p.step₁.ge | simp [x,a]

/-- The three-layer root determines the same real transform even for an
input that is not presented as the theta number of a finite graph. -/
theorem coneTransform_three_of_root {k h : ℝ} (hk : 1 ≤ k) (hh : 0<h)
    (hadm : 2*k*h+h^2<1) (hr : radicalEquation k h) :
    coneTransform 3 (k+1)=k+1+h := by
  let p := threeLayerSaturated hk hh hadm hr
  have hk0 : 0<k := by linarith
  have hkh : 0<k+h := by linarith
  have hs : 0<1/(k+h) := by positivity
  have hsb : 1/(k+h)<1/k := (div_lt_div_iff₀ hkh hk0).2 (by linarith)
  have opt : IsGreatest {s : ℝ | 0<s ∧ Nonempty (ScalarConePath 3 (1/k) s)} (1/(k+h)) := by
    refine ⟨⟨hs,⟨p.toPath hs.le⟩⟩,?_⟩
    rintro σ ⟨_,⟨z⟩⟩
    let f : FeasibleThree (1/k) σ := {
      x₀ := z.x 0, x₁ := z.x 1, x₂ := z.x 2, a₀ := z.a 0, a₁ := z.a 1, a₂ := z.a 2
      nonneg_x₀ := z.xpos 0 (by decide), nonneg_x₁ := z.xpos 1 (by decide), nonneg_x₂ := z.xpos 2 (by decide)
      nonneg_a₀ := z.apos 0 (by decide), nonneg_a₁ := z.apos 1 (by decide), nonneg_a₂ := z.apos 2 (by decide)
      unit₀ := z.unit 0 (by decide), unit₁ := z.unit 1 (by decide), unit₂ := z.unit 2 (by decide)
      base := z.base.le, step₀ := z.step 0 (by decide), step₁ := z.step 1 (by decide)
      apex := by
        have h := z.step 2 (by decide)
        change σ ≤ z.x 2*z.x 3+(1/k)*z.a 2*z.a 3 at h
        simpa only [z.apex_x,z.apex_a,mul_one,mul_zero,add_zero] using h }
    exact p.bounds_feasible f (by positivity) ((div_le_one hk0).2 hk) hs.le hsb
  rw [coneTransform,if_neg (by linarith : k+1≠1),add_sub_cancel_right,opt.csSup_eq]
  simp only [one_div,inv_inv]
  ring

end MycielskiTheta
