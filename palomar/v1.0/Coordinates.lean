module

public import ThreeLayerPolynomial
import all ThreeLayerPolynomial
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-! An admissible root produces an explicit saturated chain of three layers. -/

noncomputable section

namespace MycielskiTheta

open GeneralizedMycielski.ThreeLayerPolynomial

/-- Coordinates of the extremal three-layer path, including their order.
The parameter is b=1/k and the terminal amplitude is s=1/(k+h). -/
theorem three_layer_coordinates {k h : ℝ} (hk : 1 ≤ k) (hh : 0 < h)
    (hadm : 2*k*h+h^2 < 1) (hrad : radicalEquation k h) :
    let b := 1/k
    let s := 1/(k+h)
    ∃ x y z w v : ℝ, 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ 0 ≤ w ∧ 0 ≤ v ∧
      x^2+z^2=1 ∧ y^2+w^2=1 ∧ s^2+v^2=1 ∧
      x^2-b*z^2 = -s ∧ x*y+b*z*w=s ∧ y*s+b*w*v=s ∧ x ≤ y ∧ y ≤ s := by
  let b := 1/k
  let s := 1/(k+h)
  let q := h/((k+1)*(k+h))
  let x := Real.sqrt q
  let z := Real.sqrt (1-q)
  let y := x*(2*k+1+h)/(1+h)
  let w := z*(1-h)/(1+h)
  let v := Real.sqrt (1-s^2)
  have hk0 : 0 < k := by linarith
  have hk1 : 0 < k+1 := by linarith
  have hkh : 0 < k+h := by linarith
  have hh1 : 0 < 1+h := by linarith
  have hsmall : h < 1 := by
    nlinarith only [hadm, hh, sq_nonneg h, mul_nonneg (sub_nonneg.mpr hk) hh.le]
  have hb : 0 < b := by dsimp [b]; positivity
  have hs : 0 < s := by dsimp [s]; positivity
  have hs1 : s ≤ 1 := by
    dsimp [s]
    exact (div_le_one hkh).2 (by linarith)
  have hq : 0 ≤ q := (div_pos hh (mul_pos hk1 hkh)).le
  have hq1 : q ≤ 1 := by
    apply (div_le_one (mul_pos hk1 hkh)).2
    nlinarith only [hk0, sq_nonneg k, mul_nonneg hk0.le hh.le]
  have hx0 : 0 ≤ x := Real.sqrt_nonneg _
  have hz0 : 0 ≤ z := Real.sqrt_nonneg _
  have hv0 : 0 ≤ v := Real.sqrt_nonneg _
  have hy0 : 0 ≤ y := div_nonneg (mul_nonneg hx0 (by linarith)) hh1.le
  have hw0 : 0 ≤ w := div_nonneg (mul_nonneg hz0 (by linarith)) hh1.le
  have hx : x^2 = q := Real.sq_sqrt hq
  have hz : z^2 = 1-q := Real.sq_sqrt (by linarith)
  have hv : v^2 = 1-s^2 := Real.sq_sqrt (by
    have hi := pow_le_pow_left₀ hs.le hs1 2
    nlinarith only [hi])
  have base : x^2-b*z^2 = -s := by
    rw [hx, hz]
    dsimp [b,s,q]
    field_simp [hk0.ne', hk1.ne', hkh.ne'] <;> ring
  have first : x*y+b*z*w = s := by
    calc
      _ = (x^2*(2*k+1+h)+b*z^2*(1-h))/(1+h) := by dsimp only [y,w]; ring
      _ = _ := by
        rw [hx, hz]
        dsimp [q,b,s]
        field_simp [hk0.ne',hk1.ne',hkh.ne',hh1.ne'] <;> ring
  have norm1 : y^2+w^2 = 1 := by
    calc
      _ = (x^2*(2*k+1+h)^2+z^2*(1-h)^2)/(1+h)^2 := by dsimp only [y,w]; field_simp [hh1.ne'] <;> ring
      _ = _ := by
        rw [hx, hz]
        dsimp [q]
        field_simp [hk1.ne',hkh.ne',hh1.ne'] <;> ring
  let D := 2*k^2+2*k*h+h^2-1
  have hd : 0 < D := by
    dsimp [D]
    nlinarith only [sq_nonneg (k-1), hk, mul_pos hk0 hh, sq_nonneg h]
  have hy : y = (1-2*k*h-h^2)/D := hrad
  have pair : b^2*(1-s^2)*(1+y) = s^2*(1-y) := by
    rw [hy]
    dsimp only [b,s]
    field_simp [hk0.ne',hkh.ne',hd.ne'] <;> dsimp [D] <;> ring
  have hw : w^2 = 1-y^2 := by linarith
  have sqfinal : (b*w*v)^2 = (s*(1-y))^2 := by
    calc
      _ = (b^2*(1-s^2)*(1+y))*(1-y) := by rw [mul_pow, mul_pow, hv, hw]; ring
      _ = _ := by rw [pair]; ring
  have y1 : y ≤ 1 := by nlinarith only [norm1, sq_nonneg (y-1), sq_nonneg w]
  have L0 : 0 ≤ b*w*v := mul_nonneg (mul_nonneg hb.le hw0) hv0
  have R0 : 0 ≤ s*(1-y) := mul_nonneg hs.le (sub_nonneg.mpr y1)
  have prodZero : (b*w*v-s*(1-y))*(b*w*v+s*(1-y)) = 0 := by nlinarith only [sqfinal]
  have last : y*s+b*w*v=s := by
    rcases mul_eq_zero.mp prodZero with heq | heq <;> linarith
  have xy : x ≤ y := by
    change x ≤ x*(2*k+1+h)/(1+h)
    apply (le_div_iff₀ hh1).2
    nlinarith only [mul_nonneg hx0 hk0.le]
  have ys : y ≤ s := by
    rw [hy]
    change (1-2*k*h-h^2)/D ≤ 1/(k+h)
    apply (div_le_div_iff₀ hd hkh).2
    dsimp [D]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hk) (show 0 ≤ 2*k+1 by linarith),
      mul_nonneg (show 0 ≤ 2*k-1 by linarith) hh.le,
      mul_nonneg (sq_nonneg k) hh.le, mul_nonneg hk0.le (sq_nonneg h),
      sq_nonneg h, pow_nonneg hh.le 3]
  exact ⟨x,y,z,w,v,hx0,hy0,hz0,hw0,hv0,by rw [hx,hz]; ring,norm1,
    by rw [hv]; ring,base,first,last,xy,ys⟩

end MycielskiTheta
