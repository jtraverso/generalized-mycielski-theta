module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The admissible sextic for three layers

Here \(k=t-1\) and \(h\) denotes the increase above \(t\). The result
identifies the roots of the radical equation with those of the sextic
on the entire admissible branch, keeping the sign hypotheses explicit.
-/

noncomputable section

namespace GeneralizedMycielski.ThreeLayerPolynomial

/-- The sextic in the increase \(h\), with parameter \(k=t-1\). -/
def polynomial (k h : ℝ) : ℝ :=
  h ^ 6 + (4*k - 2)*h ^ 5 + (4*k ^ 2 - 12*k - 1)*h ^ 4 -
    4*(7*k ^ 2 + k - 1)*h ^ 3 - (2*k - 1)*(16*k ^ 2 + 10*k - 1)*h ^ 2 -
    2*(2*k - 1)*(2*k + 1)*(2*k ^ 2 - 1)*h + 1

/-- The branch-sensitive equation before removing its square root. -/
def radicalEquation (k h : ℝ) : Prop :=
  Real.sqrt (h / ((k + 1)*(k + h))) * (2*k + 1 + h) / (1 + h) =
    (1 - 2*k*h - h ^ 2) / (2*k ^ 2 + 2*k*h + h ^ 2 - 1)

/-- Exact polynomial identity before cancellation of the nonvanishing factor. -/
theorem squared_residual_factor (k h : ℝ) :
    h*(2*k + 1 + h)^2*(2*k^2 + 2*k*h + h^2 - 1)^2 -
        (k + 1)*(k + h)*(1+h)^2*(1-2*k*h-h^2)^2 =
      -k*(h + k + 1)*polynomial k h := by
  unfold polynomial
  ring

/-- The algebraic description of the open interval
\(0<h<\sqrt{k^2+1}-k\). -/
theorem admissible_upper_iff {k h : ℝ} (hk : 1 ≤ k) (hh : 0 < h) :
    2*k*h + h ^ 2 < 1 ↔ h < Real.sqrt (k ^ 2 + 1) - k := by
  have hroot := Real.sq_sqrt (show 0 ≤ k ^ 2 + 1 by positivity)
  have hp : 0 ≤ Real.sqrt (k ^ 2 + 1) := Real.sqrt_nonneg _
  have hsum : 0 < h + k := by linarith
  constructor
  · intro hadm
    by_contra! hneg
    have hx : Real.sqrt (k ^ 2 + 1) ≤ h + k := by linarith
    have hsq := pow_le_pow_left₀ hp hx 2
    nlinarith
  · intro hadm
    have hx : 0 < Real.sqrt (k ^ 2 + 1) - (h+k) := by linarith
    have hy : 0 < Real.sqrt (k ^ 2 + 1) + (h+k) := by linarith
    nlinarith only [mul_pos hx hy, hroot]

/-- The paper's sextic has precisely the same solutions as its radical equation
on the admissible branch. The statement holds for every real input \(k\ge1\). -/
theorem radical_iff_polynomial {k h : ℝ} (hk : 1 ≤ k) (hh : 0 < h)
    (hadm : 2*k*h + h ^ 2 < 1) : radicalEquation k h ↔ polynomial k h = 0 := by
  let E := (k+1)*(k+h)
  let A := 2*k+1+h
  let B := 1+h
  let C := 1-2*k*h-h^2
  let D := 2*k^2+2*k*h+h^2-1
  let u := Real.sqrt (h/E)
  let a := u*A*D
  let c := C*B
  have hkpos : 0 < k := by linarith
  have hE : 0 < E := by dsimp [E]; positivity
  have hA : 0 < A := by dsimp [A]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  have hC : 0 < C := by dsimp [C]; linarith
  have hD : 0 < D := by
    dsimp [D]
    nlinarith only [sq_nonneg (k-1), hk, mul_pos hkpos hh, sq_nonneg h]
  have hU : 0 ≤ u := Real.sqrt_nonneg _
  have hA' : 0 ≤ a := mul_nonneg (mul_nonneg hU hA.le) hD.le
  have hC' : 0 ≤ c := (mul_pos hC hB).le
  have hu : u^2 = h/E := Real.sq_sqrt (div_nonneg hh.le hE.le)
  have huE : u^2*E = h := by rw [hu, div_mul_cancel₀ _ hE.ne']
  have identity : E*(a^2-c^2) = -k*(h+k+1)*polynomial k h := by
    calc
      _ = (u^2*E)*A^2*D^2-E*B^2*C^2 := by dsimp only [a, c]; ring
      _ = _ := by rw [huE]; exact squared_residual_factor k h
  change (u*A/B=C/D) ↔ polynomial k h = 0
  rw [div_eq_div_iff hB.ne' hD.ne']
  change a = c ↔ polynomial k h = 0
  constructor
  · intro heq
    rw [heq, sub_self, mul_zero] at identity
    have hfac : -k*(h+k+1) ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hkpos.ne') (by linarith)
    exact (mul_eq_zero.mp identity.symm).resolve_left hfac
  · intro hpoly
    rw [hpoly, mul_zero] at identity
    have hsq := (mul_eq_zero.mp identity).resolve_left hE.ne'
    have hprod : (a-c)*(a+c) = 0 := by nlinarith only [hsq]
    rcases mul_eq_zero.mp hprod with heq | heq <;> linarith

end GeneralizedMycielski.ThreeLayerPolynomial
