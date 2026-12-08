module

public import ConeBlocks
import all ConeBlocks
public import Mathlib.Tactic

@[expose] public section

noncomputable section
namespace MycielskiTheta.ConeRate

/-- Rational coordinates on the first quadrant of the unit circle. -/
def X (z : ℝ) : ℝ := 2*z/(1+z^2)
def A (z : ℝ) : ℝ := (1-z^2)/(1+z^2)

theorem denom_pos (z : ℝ) : 0 < 1+z^2 := by positivity

theorem circle (z : ℝ) : X z ^ 2 + A z ^ 2 = 1 := by
  unfold X A
  field_simp [(denom_pos z).ne'] <;> ring

theorem link_identity (b u v : ℝ) :
    (X u*X v + b*A u*A v - b)*(1+u^2)*(1+v^2) =
      -2*(b*(u^2+v^2)-2*u*v) := by
  unfold X A
  field_simp [(denom_pos u).ne', (denom_pos v).ne'] <;> ring

theorem coordinates {x a : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ a) (hc : x^2+a^2=1) :
    let z := x/(1+a)
    0 ≤ z ∧ z ≤ 1 ∧ X z = x ∧ A z = a := by
  let z := x/(1+a)
  have hd : 0 < 1+a := by linarith
  have hzx : z*(1+a) = x := div_mul_cancel₀ _ hd.ne'
  have hza : z^2*(1+a) = 1-a := by
    apply mul_right_cancel₀ hd.ne'
    calc
      z^2*(1+a)*(1+a) = (z*(1+a))^2 := by ring
      _ = (1-a)*(1+a) := by rw [hzx]; nlinarith only [hc]
  have hd' : (1+z^2)*(1+a)=2 := by nlinarith only [hza]
  change 0 ≤ z ∧ z ≤ 1 ∧ X z = x ∧ A z = a
  refine ⟨div_nonneg hx hd.le, (div_le_one hd).2 ?_, ?_, ?_⟩
  · have h : x ≤ 1 := by
      by_contra! hn
      nlinarith only [hc,sq_nonneg a,mul_pos (sub_pos.mpr hn) (show 0 < x+1 by linarith)]
    linarith
  · apply (div_eq_iff (denom_pos z).ne').2
    calc
      2*z = z*((1+z^2)*(1+a)) := by rw [hd']; ring
      _ = (z*(1+a))*(1+z^2) := by ring
      _ = _ := by rw [hzx]
  · apply (div_eq_iff (denom_pos z).ne').2
    nlinarith only [hza]

/-- The geometric expansion factor for base reciprocal b. -/
def factor (b : ℝ) : ℝ := (1+Real.sqrt (1-b^2))/b

theorem factor_spec {b : ℝ} (hb : 0 < b) (hb1 : b < 1) :
    1 < factor b ∧ b*((factor b)^2+1)=2*factor b := by
  have hsq := Real.sq_sqrt (show 0 ≤ 1-b^2 by nlinarith only [mul_pos (sub_pos.mpr hb1) (show 0 < 1+b by linarith)])
  constructor
  · apply (lt_div_iff₀ hb).2
    linarith only [hb1, Real.sqrt_nonneg (1-b^2)]
  · have hden : factor b*b=1+Real.sqrt (1-b^2) := div_mul_cancel₀ _ hb.ne'
    apply mul_right_cancel₀ hb.ne'
    calc
      b*(factor b^2+1)*b = (factor b*b)^2+b^2 := by ring
      _ = 2*(factor b*b) := by rw [hden]; nlinarith only [hsq]
      _ = _ := by ring

end MycielskiTheta.ConeRate
