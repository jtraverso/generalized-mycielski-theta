module

public import ExponentialGeometry
import all ExponentialGeometry

@[expose] public section

noncomputable section
namespace MycielskiTheta.ConeRate

/-- A geometric path with z_i = q^i / q^r; its final point is the apex. -/
def geometricPath {b q : ℝ} (hb : 0 < b) (hq : 1 < q) (he : b*(q^2+1)=2*q)
    (r : ℕ) :
    ScalarConePath r b (b-(1+b)*(X (1/q^r))^2) := by
  let z (i : ℕ) := q^i / q^r
  have hq0 : 0 < q := by linarith
  have zpos (i) : 0 ≤ z i := by dsimp [z]; positivity
  have zle (i) (hi : i ≤ r) : z i ≤ 1 := by
    exact (div_le_one (pow_pos hq0 r)).2 (pow_le_pow_right₀ hq.le hi)
  have znext (i) : z (i+1) = q*z i := by dsimp [z]; rw [pow_succ]; ring
  have zfirst : z 0 = 1/q^r := by simp [z]
  have zlast : z r = 1 := by simp [z,hq0.ne']
  refine { x := fun i => X (z i), a := fun i => A (z i),
           xpos := fun i _ => div_nonneg (mul_nonneg (by norm_num) (zpos i)) (denom_pos _).le,
           apos := ?_, unit := fun i _ => circle _, base := ?_, apex_x := ?_, apex_a := ?_, step := ?_ }
  · intro i hi
    exact div_nonneg (sub_nonneg.mpr (by simpa using pow_le_pow_left₀ (zpos i) (zle i hi) 2)) (denom_pos _).le
  · rw [zfirst]
    nlinarith only [congrArg (fun t : ℝ => b*t) (circle (1/q^r))]
  · norm_num [zlast,X]
  · simp [zlast,A]
  · intro i hi
    have eqz : b*((z i)^2+(z (i+1))^2)-2*z i*z (i+1)=0 := by
      rw [znext]
      linear_combination (z i)^2 * he
    have id := link_identity b (z i) (z (i+1))
    rw [eqz,mul_zero] at id
    have hn := mul_ne_zero (denom_pos (z i)).ne' (denom_pos (z (i+1))).ne'
    rw [mul_assoc] at id
    have heq := (mul_eq_zero.mp id).resolve_right hn
    nlinarith only [heq,mul_nonneg (show 0 ≤ 1+b by linarith) (sq_nonneg (X (1/q^r)))]

/-- An attained optimum has deficit at most 4(1+b)/q^(2r), including
heights for which the geometric trial parameter is nonpositive. -/
theorem optimal_upper {r : ℕ} {b s q : ℝ} (hb : 0 < b) (hq : 1 < q)
    (he : b*(q^2+1)=2*q)
    (opt : IsGreatest {c : ℝ | 0 < c ∧ Nonempty (ScalarConePath r b c)} s) :
    (b-s)*(q^r)^2 ≤ 4*(1+b) := by
  let z := 1/q^r
  let d := (1+b)*(X z)^2
  have hq0 : 0 < q := by linarith
  have hzpos : 0 < z := by dsimp [z]; positivity
  have htrial : b-d ≤ s := by
    by_cases h : 0 < b-d
    · exact opt.2 ⟨h, ⟨geometricPath hb hq he r⟩⟩
    · linarith only [h,opt.1.1]
  have hX : X z ≤ 2*z := by
    apply (div_le_iff₀ (denom_pos z)).2
    nlinarith only [mul_nonneg hzpos.le (sq_nonneg z)]
  have hsquare := pow_le_pow_left₀ (show 0 ≤ X z from div_nonneg (by positivity) (denom_pos z).le) hX 2
  have hdiff : b-s ≤ (1+b)*(2*z)^2 := by
    have h := mul_le_mul_of_nonneg_left hsquare (show 0 ≤ 1+b by linarith)
    change b-((1+b)*(X z)^2) ≤ s at htrial
    linarith only [htrial,h]
  calc
    _ ≤ ((1+b)*(2*z)^2)*(q^r)^2 := mul_le_mul_of_nonneg_right hdiff (sq_nonneg _)
    _ = _ := by dsimp [z]; field_simp [hq0.ne'] <;> ring

end MycielskiTheta.ConeRate
