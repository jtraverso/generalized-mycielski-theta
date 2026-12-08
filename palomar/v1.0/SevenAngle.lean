module

public import ThreeLayerPolynomial
import all ThreeLayerPolynomial
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic

@[expose] public section

namespace MycielskiTheta
open GeneralizedMycielski.ThreeLayerPolynomial

/-- On the theta-two fiber the secant parameter lies on the admissible
branch of the sextic. The calculation uses the triple and double angle laws. -/
theorem admissible_sextic_sec_pi_seven :
    let h := 1/Real.cos (Real.pi/7)-1
    0 < h ∧ 2*1*h+h^2 < 1 ∧ polynomial 1 h = 0 := by
  dsimp only
  let x := Real.pi / 7
  let c := Real.cos x
  let h := 1/c - 1
  have hx : 0 < x := by dsimp [x]; positivity
  have hxp : x < Real.pi/4 := by dsimp [x]; linarith [Real.pi_pos]
  have hc1 : c < 1 := by
    simpa [c] using Real.cos_lt_cos_of_nonneg_of_le_pi (x := 0) (y := x)
      (by norm_num) (by linarith [Real.pi_pos]) hx
  have hco : Real.sqrt 2/2 < c := by
    simpa [c,Real.cos_pi_div_four] using
      Real.cos_lt_cos_of_nonneg_of_le_pi hx.le (by linarith [Real.pi_pos] : Real.pi/4 ≤ Real.pi) hxp
  have hc : 0 < c := lt_trans (by positivity) hco
  have hh : 0 < h := by
    apply sub_pos.mpr
    exact (lt_div_iff₀ hc).2 (by simpa using hc1)
  have hadm : 2*1*h+h^2 < 1 := by
    apply (admissible_upper_iff (k := 1) (by norm_num) hh).2
    norm_num only [one_pow,one_add_one_eq_two]
    change 1/c-1 < Real.sqrt 2-1
    apply sub_lt_sub_right _ _
    apply (div_lt_iff₀ hc).2
    have hs : 0 < Real.sqrt 2 := by positivity
    nlinarith only [mul_lt_mul_of_pos_left hco hs, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have hcos : Real.cos (2*(2*x)) = -Real.cos (3*x) := by
    rw [show 2*(2*x) = Real.pi-3*x by dsimp [x]; ring, Real.cos_pi_sub]
  rw [Real.cos_two_mul, Real.cos_two_mul, Real.cos_three_mul] at hcos
  have hfac : (c+1)*(8*c^3-4*c^2-4*c+1) = 0 := by
    dsimp [c]
    nlinarith only [hcos]
  have hcubic := (mul_eq_zero.mp hfac).resolve_left (by positivity)
  have hpoly : polynomial 1 h = 0 := by
    have hid : polynomial 1 h * c^6 = 8*c^3-4*c^2-4*c+1 := by
      dsimp [polynomial,h]
      field_simp [hc.ne'] <;> ring
    exact (mul_eq_zero.mp (hid.trans hcubic)).resolve_right (pow_ne_zero _ hc.ne')
  exact ⟨hh,hadm,hpoly⟩

end MycielskiTheta
