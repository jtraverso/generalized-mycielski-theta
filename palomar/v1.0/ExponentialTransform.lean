module

public import ScalarDomain
import all ScalarDomain
public import ExponentialRate
import all ExponentialRate

@[expose] public section

noncomputable section
namespace MycielskiTheta

/-- These estimates apply to every real input t>2 of the scalar transform,
whether or not the input is attained by a finite graph. -/
theorem coneTransform_exponential_rate {t : ℝ} (h2 : 2 < t) {r : ℕ} (hr : 0 < r) :
    let q := t-1 + Real.sqrt (t*(t-2))
    let b := 1/(t-1)
    let D := 1+Real.sqrt (2/b)/(q-1)
    (1/(b^2*D^2))/(q^r)^2 ≤ coneTransform r t - t ∧
    coneTransform r t - t ≤ (4*(1+b)^2/b^2)/(q^r)^2 := by
  have hd : 0 < t-1 := by linarith
  have hb : 0 < 1/(t-1) := by positivity
  have h1 : 1/(t-1) ≤ 1 := (div_le_one hd).2 (by linarith)
  have ht : t ≠ 1 := by linarith
  simpa only [coneTransform,if_neg ht] using
    ConeRate.optimal_rate h2 hr (real_scalar_optimum hr hb h1)

end MycielskiTheta
