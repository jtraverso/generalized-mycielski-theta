module

public import SDPOptimum
import all SDPOptimum
public import ExponentialWitness
import all ExponentialWitness
public import ExponentialLower
import all ExponentialLower
public import ScalarDomain
import all ScalarDomain

@[expose] public section

noncomputable section
namespace MycielskiTheta.ConeRate

/-- For every real input above two, any greatest positive feasible
parameter gives explicit two-sided exponential estimates. -/
theorem optimal_rate {t : ℝ} (h2 : 2 < t) {r : ℕ} (hr : 0 < r) {s : ℝ}
    (hop : IsGreatest {c : ℝ | 0 < c ∧ Nonempty (ScalarConePath r (1/(t-1)) c)} s) :
    let q := t-1 + Real.sqrt (t*(t-2))
    let b := 1/(t-1)
    let D := 1+Real.sqrt (2/b)/(q-1)
    (1/(b^2*D^2))/(q^r)^2 ≤ 1+1/s - t ∧
    1+1/s - t ≤ (4*(1+b)^2/b^2)/(q^r)^2 := by
  let k := t-1
  let q := t-1+Real.sqrt (t*(t-2))
  let b := 1/k
  let D := 1+Real.sqrt (2/b)/(q-1)
  let v := 1+1/s - t
  change (1/(b^2*D^2))/(q^r)^2 ≤ v ∧ v ≤ (4*(1+b)^2/b^2)/(q^r)^2
  have hk : 0 < k := by dsimp [k]; linarith
  have hb : 0 < b := by dsimp [b]; positivity
  have hb1 : b < 1 := (div_lt_one hk).2 (by dsimp [k]; linarith)
  have hq : 1 < q := by dsimp [q]; linarith only [h2,Real.sqrt_nonneg (t*(t-2))]
  have hq0 : 0 < q := by linarith
  have hq1 : 0 < q-1 := sub_pos.mpr hq
  have hD : 0 < D := by dsimp [D]; positivity
  have hsr := Real.sq_sqrt (mul_nonneg (by linarith : 0 ≤ t) (by linarith : 0 ≤ t-2))
  have he : b*(q^2+1)=2*q := by
    dsimp only [b]
    field_simp [hk.ne']
    dsimp only [k,q]
    nlinarith only [hsr]
  have hs : 0 < s := hop.1.1
  obtain ⟨p⟩ := hop.1.2
  have hl := ConeRate.feasible_lower hb hq he p
  have hu := ConeRate.optimal_upper hb hq he hop
  have hsmin : b ≤ s*(1+b) := (div_le_iff₀ (show 0 < 1+b by linarith)).1
    (hop.2 ⟨div_pos hb (by linarith),⟨scalarConstantPath hr hb hb1.le⟩⟩)
  have hdel : 0 ≤ b-s := by
    have hh := congrArg (fun z : ℝ => b*z) (p.unit 0 (Nat.zero_le _))
    nlinarith only [hh,p.base,sq_nonneg (p.x 0),mul_nonneg hb.le (sq_nonneg (p.x 0))]
  have prod : v*b*s=b-s := by
    dsimp only [v,b]
    field_simp [hk.ne',hs.ne']
    dsimp only [k]
    ring
  have hv : 0 ≤ v := by
    by_contra! hn
    linarith only [mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hn hb) hs, prod,hdel]
  have hQ : 0 < (q^r)^2 := by positivity
  change 1 ≤ (q^r)^2*D^2*(b-s) at hl
  constructor
  · apply (div_le_iff₀ hQ).2
    apply (div_le_iff₀ (mul_pos (sq_pos_of_pos hb) (sq_pos_of_pos hD))).2
    calc
      1 ≤ (q^r)^2*D^2*(b-s) := hl
      _ = (v*(q^r)^2*b*D^2)*s := by rw [← prod]; ring
      _ ≤ (v*(q^r)^2*b*D^2)*b :=
        mul_le_mul_of_nonneg_left (by linarith only [hdel]) (by positivity)
      _ = _ := by ring
  · apply (le_div_iff₀ hQ).2
    apply (le_div_iff₀ (sq_pos_of_pos hb)).2
    calc
      (v*(q^r)^2)*b^2 = (v*(q^r)^2*b)*b := by ring
      _ ≤ (v*(q^r)^2*b)*(s*(1+b)) := mul_le_mul_of_nonneg_left hsmin (by positivity)
      _ = ((b-s)*(q^r)^2)*(1+b) := by rw [← prod]; ring
      _ ≤ (4*(1+b))*(1+b) := mul_le_mul_of_nonneg_right hu (by linarith)
      _ = _ := by ring

end MycielskiTheta.ConeRate
namespace MycielskiTheta

/-- The actual complementary-theta increment at fixed t>2 has order
q^(-2r). The constants depend only on t and hold from the first height. -/
theorem theta_exponential_rate {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) {t : ℝ} (ht : LovaszTheta.theta Gᶜ = t)
    (h2 : 2 < t) {r : ℕ} (hr : 0 < r) :
    let q := t-1 + Real.sqrt (t*(t-2))
    let b := 1/(t-1)
    let D := 1+Real.sqrt (2/b)/(q-1)
    (1/(b^2*D^2))/(q^r)^2 ≤ LovaszTheta.theta (generalizedGraph r G)ᶜ - t ∧
    LovaszTheta.theta (generalizedGraph r G)ᶜ - t ≤ (4*(1+b)^2/b^2)/(q^r)^2 := by
  let H := generalizedGraph r G
  let s := 1/(LovaszTheta.theta Hᶜ-1)
  have hop := cone_scalar_optimum G hr (show 1 < LovaszTheta.theta Gᶜ by linarith)
  rw [ht] at hop
  have hc := ConeRate.optimal_rate (s := s) h2 hr hop
  have he : 1+1/s-t = LovaszTheta.theta Hᶜ - t := by
    simp only [s,one_div,inv_inv]
    ring
  dsimp only at hc ⊢
  rw [he] at hc
  exact hc

end MycielskiTheta
