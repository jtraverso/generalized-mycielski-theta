module

public import ExponentialGeometry
import all ExponentialGeometry

@[expose] public section

noncomputable section
namespace MycielskiTheta.ConeRate

private theorem next_le {b s q u v : ℝ} (hb : 0 < b) (hq : 1 < q)
    (he : b*(q^2+1)=2*q) (hd : 0 ≤ b-s)
    (hu : 0 ≤ u) (hu' : u ≤ 1) (hv : 0 ≤ v) (hv' : v ≤ 1)
    (step : s ≤ X u*X v + b*A u*A v) :
    v ≤ q*u + Real.sqrt (2/b)*Real.sqrt (b-s) := by
  have hq0 : 0 < q := by linarith
  let E := b*(u^2+v^2)-2*u*v
  have hu2 : u^2 ≤ 1 := by simpa using pow_le_pow_left₀ hu hu' 2
  have hv2 : v^2 ≤ 1 := by simpa using pow_le_pow_left₀ hv hv' 2
  have hD : (1+u^2)*(1+v^2) ≤ 4 := by
    calc
      _ ≤ 2*2 := mul_le_mul (by linarith) (by linarith) (denom_pos _).le (by norm_num)
      _ = _ := by norm_num
  have h1 := mul_le_mul_of_nonneg_right (sub_le_sub_right step b)
      (mul_nonneg (denom_pos u).le (denom_pos v).le)
  have id := link_identity b u v
  rw [mul_assoc (X u*X v+b*A u*A v-b)] at id
  rw [id] at h1
  have hE : E ≤ 2*(b-s) := by
    have h2 := mul_le_mul_of_nonneg_left hD hd
    dsimp [E]
    nlinarith only [h1, h2]
  have hsqr := Real.sq_sqrt (show 0 ≤ 2/b by positivity)
  have hdqr := Real.sq_sqrt hd
  let L := Real.sqrt (2/b)*Real.sqrt (b-s)
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hL2 : b*L^2=2*(b-s) := by
    dsimp [L]; rw [mul_pow,hsqr,hdqr]; field_simp [hb.ne']
  change v ≤ q*u + L
  by_contra! hn
  have hpositive : 0 < v-q*u := by linarith
  have hq2 : 0 ≤ q^2-1 := by nlinarith only [mul_pos (sub_pos.mpr hq) (show 0 < q+1 by linarith)]
  have hfac : q*E-q*b*(v-q*u)^2 = b*u*(v-q*u)*(q^2-1) := by
    dsimp [E]
    linear_combination (u*v)*he
  have hsmall : b*(v-q*u)^2 ≤ E := by
    apply (mul_le_mul_iff_right₀ hq0).1
    nlinarith only [hfac,mul_nonneg (mul_nonneg (mul_nonneg hb.le hu) hpositive.le) hq2]
  have habs : L^2 < (v-q*u)^2 := by
    nlinarith only [mul_pos (show 0 < v-q*u-L by linarith) (show 0 < v-q*u+L by linarith)]
  linarith only [mul_lt_mul_of_pos_left habs hb,hL2,hsmall,hE]

/-- Every feasible path, including its apex, requires a deficit
of order at least the inverse squared geometric expansion. -/
theorem feasible_lower {r : ℕ} {b s q : ℝ} (hb : 0 < b) (hq : 1 < q)
    (he : b*(q^2+1)=2*q) (p : ScalarConePath r b s) :
    1 ≤ (q^r)^2*(1+Real.sqrt (2/b)/(q-1))^2*(b-s) := by
  let z (i : ℕ) := p.x i / (1+p.a i)
  let e := Real.sqrt (b-s)
  let c := Real.sqrt (2/b)
  let d := c/(q-1)
  have hq0 : 0 < q := by linarith
  have hd : 0 ≤ d := div_nonneg (Real.sqrt_nonneg _) (sub_pos.mpr hq).le
  have base : (1+b)*(p.x 0)^2 = b-s := by
    have h := congrArg (fun t : ℝ => b*t) (p.unit 0 (Nat.zero_le _))
    nlinarith only [h,p.base]
  have hdel : 0 ≤ b-s := by rw [← base]; positivity
  have he2 : e^2 = b-s := Real.sq_sqrt hdel
  have hemen : 0 ≤ e := Real.sqrt_nonneg _
  have coords (i) (hi : i ≤ r) :
      0 ≤ z i ∧ z i ≤ 1 ∧ X (z i) = p.x i ∧ A (z i) = p.a i :=
    coordinates (p.xpos i hi) (p.apos i hi) (p.unit i hi)
  have h0 : z 0 ≤ e := by
    have hp0 : 0 ≤ p.a 0 := p.apos 0 (Nat.zero_le _)
    have hx : p.x 0 ≤ e := by
      by_contra! hn
      nlinarith only [mul_pos (sub_pos.mpr hn) (show 0 < p.x 0+e by linarith),
        he2,base,mul_nonneg hb.le (sq_nonneg (p.x 0))]
    exact le_trans (div_le_self (p.xpos 0 (Nat.zero_le _)) (by linarith)) hx
  have zlast : z r = 1 := by simp [z,p.apex_x,p.apex_a]
  have shift : d*(q-1)=c := div_mul_cancel₀ _ (sub_pos.mpr hq).ne'
  have bound : ∀ i, i ≤ r → z i+d*e ≤ q^i*((1+d)*e) := by
    intro i
    induction i with
    | zero =>
      intro _
      rw [pow_zero,one_mul]
      linarith only [h0]
    | succ i ih =>
      intro hi
      have hj := Nat.le_of_succ_le hi
      obtain ⟨h1,h2,h3,h4⟩ := coords i hj
      obtain ⟨h5,h6,h7,h8⟩ := coords (i+1) hi
      have hs : s ≤ X (z i)*X (z (i+1))+b*A (z i)*A (z (i+1)) := by
        rw [h3,h4,h7,h8]; exact p.step i hi
      have hnext := next_le hb hq he hdel h1 h2 h5 h6 hs
      change z (i+1) ≤ q*z i+c*e at hnext
      have hshift := congrArg (fun t : ℝ => t*e) shift
      rw [pow_succ]
      nlinarith only [hnext,hshift,mul_le_mul_of_nonneg_left (ih hj) hq0.le]
  have hfin : 1 ≤ q^r*((1+d)*e) := by
    have h := bound r le_rfl
    rw [zlast] at h
    linarith only [h,mul_nonneg hd hemen]
  have hsq := pow_le_pow_left₀ (show (0:ℝ) ≤ 1 by norm_num) hfin 2
  rw [mul_pow,mul_pow, he2] at hsq
  change 1 ≤ (q^r)^2*(1+d)^2*(b-s)
  simpa only [one_pow,mul_assoc] using hsq

end MycielskiTheta.ConeRate
