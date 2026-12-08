module

public import GeneralExistence
import all GeneralExistence
public import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section

namespace GeneralizedMycielski.ThreeLayerPolynomial

private def leftVal (k h : ℝ) : ℝ :=
  Real.sqrt (h / ((k + 1)*(k+h))) * (2*k+1+h) / (1+h)

private def den (k h : ℝ) : ℝ := 2*k^2 + 2*k*h+h^2-1
private def rightVal (k h : ℝ) : ℝ := 2*k^2 / den k h - 1

private theorem den_pos {k h : ℝ} (hk : 1 ≤ k) (hh : 0 < h) : 0 < den k h := by
  dsimp [den]
  have hk0 : 0 < k := by linarith
  nlinarith only [hk, sq_nonneg (k-1), mul_nonneg hk0.le hh.le, sq_nonneg h]

private theorem normalized_eq {k h : ℝ} (hk : 1 ≤ k) (hh : 0 < h)
    (hr : radicalEquation k h) : leftVal k h = rightVal k h := by
  have hd := den_pos hk hh
  change leftVal k h = (1-2*k*h-h^2) / den k h at hr
  rw [hr]
  unfold rightVal
  field_simp [hd.ne']
  unfold den
  ring

private theorem upper_one {k h : ℝ} (hk : 1 ≤ k) (hh : 0 < h)
    (ha : 2*k*h+h^2 < 1) : h < 1 := by
  nlinarith only [ha, hh, sq_nonneg h, mul_nonneg (sub_nonneg.mpr hk) hh.le]

private theorem left_square {k h : ℝ} (hk : 1 ≤ k) (hh : 0 < h) :
    (leftVal k h)^2 =
      1 - k/(k+1)*((1-h)/(1+h))^2*(1+1/(k+h)) := by
  have hk0 : 0 < k := by linarith
  have ha : 0 < k+1 := by linarith
  have hb : 0 < k+h := by linarith
  have hc : 0 < 1+h := by linarith
  have hrad : 0 ≤ h / ((k+1)*(k+h)) := (div_pos hh (mul_pos ha hb)).le
  unfold leftVal
  rw [div_pow, mul_pow, Real.sq_sqrt hrad]
  field_simp [ha.ne', hb.ne', hc.ne']
  <;> ring

private theorem left_square_mono {k x y : ℝ} (hk : 1 ≤ k) (hx : 0 < x)
    (hxy : x < y) (hy1 : y < 1) : (leftVal k x)^2 ≤ (leftVal k y)^2 := by
  have hy : 0 < y := hx.trans hxy
  have hk0 : 0 < k := by linarith
  have hf : (1-y)/(1+y) ≤ (1-x)/(1+x) := by
    apply (div_le_div_iff₀ (show 0 < 1+y by linarith) (show 0 < 1+x by linarith)).2
    nlinarith only [hxy]
  have hyq : 0 ≤ (1-y)/(1+y) := div_nonneg (by linarith) (by linarith)
  have hs := pow_le_pow_left₀ hyq hf 2
  have hc : 0 ≤ k/(k+1) := div_nonneg hk0.le (by linarith)
  have hg : 1 + 1/(k+y) ≤ 1 + 1/(k+x) := by
    have h := one_div_le_one_div_of_le (show 0 < k+x by linarith)
                  (show k+x ≤ k+y by linarith)
    linarith only [h]
  have hz : 0 ≤ 1 + 1/(k+y) := by positivity
  have h1 := mul_le_mul_of_nonneg_left hs hc
  have h2 := mul_le_mul_of_nonneg_right h1 hz
  have h3 := mul_le_mul_of_nonneg_left hg (mul_nonneg hc (sq_nonneg ((1-x)/(1+x))))
  rw [left_square hk hx, left_square hk hy]
  linarith only [h2, h3]

private theorem right_strict {k x y : ℝ} (hk : 1 ≤ k) (hx : 0 < x) (hxy : x < y) :
    rightVal k y < rightVal k x := by
  have hk0 : 0 < k := by linarith
  have hsq := pow_le_pow_left₀ hx.le hxy.le 2
  have hden : den k x < den k y := by
    unfold den
    nlinarith only [hsq, mul_pos hk0 (sub_pos.mpr hxy)]
  have hc : 0 < 2*k^2 := by positivity
  have hdiv : 2*k^2 / den k y < 2*k^2 / den k x := by
    apply (div_lt_div_iff₀ (den_pos hk (hx.trans hxy)) (den_pos hk hx)).2
    exact mul_lt_mul_of_pos_left hden hc
  unfold rightVal
  linarith only [hdiv]

private theorem no_increasing_roots {k x y : ℝ} (hk : 1 ≤ k)
    (hx : 0 < x) (hxy : x < y) (hay : 2*k*y+y^2 < 1)
    (rx : radicalEquation k x) (ry : radicalEquation k y) : False := by
  have hy := hx.trans hxy
  have hsq := left_square_mono hk hx hxy (upper_one hk hy hay)
  have eqx := normalized_eq hk hx rx
  have eqy := normalized_eq hk hy ry
  rw [eqx, eqy] at hsq
  have hy0 : 0 ≤ rightVal k y := by
    rw [← eqy]
    unfold leftVal
    have hk0 : 0 < k := by linarith
    positivity
  have hlt := right_strict hk hx hxy
  have hp := mul_pos (sub_pos.mpr hlt) (show 0 < rightVal k x + rightVal k y by linarith)
  nlinarith only [hsq, hp]

/-- There is at most one solution of the original radical equation on the
whole admissible three-layer branch for every real parameter k ≥ 1. -/
theorem admissible_root_unique {k x y : ℝ} (hk : 1 ≤ k)
    (hx : 0 < x) (hax : 2*k*x+x^2 < 1) (rx : radicalEquation k x)
    (hy : 0 < y) (hay : 2*k*y+y^2 < 1) (ry : radicalEquation k y) : x = y := by
  rcases lt_trichotomy x y with h | h | h
  · exact False.elim (no_increasing_roots hk hx h hay rx ry)
  · exact h
  · exact False.elim (no_increasing_roots hk hy h hax ry rx)

/-- For every real input t=k+1 at least two the three-layer equation selects
exactly one zero of the explicit sextic in the stated open interval. -/
theorem existsUnique_admissible_sextic (k : ℝ) (hk : 1 ≤ k) :
    ∃! h : ℝ, 0 < h ∧ h < Real.sqrt (k^2 + 1) - k ∧ polynomial k h = 0 := by
  obtain ⟨h, hpos, hadm, hrad⟩ := exists_admissible_root k hk
  refine ⟨h, ⟨hpos, (admissible_upper_iff hk hpos).1 hadm,
    (radical_iff_polynomial hk hpos hadm).1 hrad⟩, ?_⟩
  rintro y ⟨hy, hylt, hpoly⟩
  have ha := (admissible_upper_iff hk hy).2 hylt
  exact admissible_root_unique hk hy ha ((radical_iff_polynomial hk hy ha).2 hpoly)
    hpos hadm hrad

end GeneralizedMycielski.ThreeLayerPolynomial
