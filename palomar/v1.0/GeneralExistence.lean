module

public import ThreeLayerPolynomial
import all ThreeLayerPolynomial
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic.FunProp

@[expose] public section

namespace GeneralizedMycielski.ThreeLayerPolynomial

/-- For every real input at least two, the admissible cubic-radical comparison
for three layers has a real zero; the sign at the upper endpoint follows from
the exact residual factorization. -/
theorem exists_admissible_root (k : ℝ) (hk : 1 ≤ k) :
    ∃ h : ℝ, 0 < h ∧ 2*k*h + h^2 < 1 ∧ radicalEquation k h := by
  let H := Real.sqrt (k^2 + 1) - k
  have hkpos : 0 < k := by linarith
  have hs := Real.sq_sqrt (show 0 ≤ k^2 + 1 by positivity)
  have hsn := Real.sqrt_nonneg (k^2 + 1)
  have hH : 0 < H := by
    dsimp [H]
    by_contra! hn
    have he : Real.sqrt (k^2 + 1) ≤ k := by linarith
    have hh := pow_le_pow_left₀ hsn he 2
    linarith
  have hend : 2*k*H + H^2 = 1 := by dsimp [H]; nlinarith only [hs]
  have hz : 1-2*k*H-H^2 = 0 := by linarith
  have hd : 2*k^2+2*k*H+H^2-1 = 2*k^2 := by linarith
  have fac := squared_residual_factor k H
  rw [hz, hd] at fac
  have hp : 0 < H*(2*k+1+H)^2*(2*k^2)^2 := by positivity
  have hmul : 0 < -k*(H+k+1)*polynomial k H := by
    rw [← fac]
    simpa using hp
  have hfac : -k*(H+k+1) < 0 := mul_neg_of_neg_of_pos (neg_lt_zero.mpr hkpos) (by positivity)
  have hpoly : polynomial k H < 0 := by
    by_contra! hn
    exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg hfac.le hn)) hmul
  have hzero : polynomial k 0 = 1 := by simp [polynomial]
  have hcont : Continuous (polynomial k) := by unfold polynomial; fun_prop
  obtain ⟨h, hh, hhroot⟩ := intermediate_value_Icc' hH.le hcont.continuousOn
    (show (0 : ℝ) ∈ Set.Icc (polynomial k H) (polynomial k 0) from
      ⟨hpoly.le, by rw [hzero]; norm_num⟩)
  have hlo : 0 < h := lt_of_le_of_ne hh.1 (by
    intro heq
    subst h
    linarith)
  have hhi : h < H := lt_of_le_of_ne hh.2 (by
    intro heq
    subst h
    linarith)
  have hadm := (admissible_upper_iff hk hlo).2 hhi
  exact ⟨h, hlo, hadm, (radical_iff_polynomial hk hlo hadm).2 hhroot⟩

end GeneralizedMycielski.ThreeLayerPolynomial
