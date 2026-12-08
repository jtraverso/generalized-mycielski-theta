module

public import SDPOptimum
import all SDPOptimum
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Tactic

@[expose] public section

noncomputable section
namespace MycielskiTheta

/-- The angle subtended by one step on the alternating odd cycle. -/
def coneAngle (r : ℕ) : ℝ := Real.pi / (2*(r:ℝ)+1)

private theorem angle_mul (r : ℕ) : coneAngle r * (2*(r:ℝ)+1) = Real.pi := by
  dsimp [coneAngle]; exact div_mul_cancel₀ _ (by positivity)

theorem coneAngle_pos (r : ℕ) : 0 < coneAngle r := by unfold coneAngle; positivity

private theorem angle_small {r : ℕ} (hr : 0 < r) : coneAngle r < Real.pi / 2 := by
  have hr' : 1 ≤ (r:ℝ) := by exact_mod_cast hr
  have h := mul_le_mul_of_nonneg_right hr' (coneAngle_pos r).le
  nlinarith only [h, angle_mul r, coneAngle_pos r]

private theorem angle_cos_pos {r : ℕ} (hr : 0 < r) : 0 < Real.cos (coneAngle r) :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [coneAngle_pos r, Real.pi_pos],angle_small hr⟩

/-- At base parameter one a constant angular decrement realizes the extremum. -/
private def circularPath (r : ℕ) : ScalarConePath r 1 (Real.cos (coneAngle r)) := by
  let d := coneAngle r
  let q (i : ℕ) := ((r:ℝ)-(i:ℝ))*d
  have hnon (i : ℕ) (hi : i ≤ r) : 0 ≤ q i :=
    mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hi)) (coneAngle_pos r).le
  have hlim (i : ℕ) : q i ≤ Real.pi/2 := by
    have hi : 0 ≤ (i:ℝ)*d := mul_nonneg (Nat.cast_nonneg _) (coneAngle_pos r).le
    dsimp only [q,d] at *
    nlinarith only [angle_mul r, hi, coneAngle_pos r]
  refine { x := fun i => Real.cos (q i), a := fun i => Real.sin (q i),
           xpos := ?_, apos := ?_, unit := ?_, base := ?_, apex_x := ?_, apex_a := ?_, step := ?_ }
  · intro i hi; exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos,hnon i hi],hlim i⟩
  · intro i hi; exact Real.sin_nonneg_of_nonneg_of_le_pi (hnon i hi) (by linarith [hlim i,Real.pi_pos])
  · intro i _; linarith only [Real.sin_sq_add_cos_sq (q i)]
  · have hq : 2*q 0 = Real.pi-d := by
      simp only [q,Nat.cast_zero,sub_zero]
      dsimp only [d]; linarith only [angle_mul r]
    have h := congrArg Real.cos hq
    rw [Real.cos_two_mul,Real.cos_pi_sub] at h
    linarith only [h,Real.sin_sq_add_cos_sq (q 0)]
  · simp [q]
  · simp [q]
  · intro i _
    have hq : q i-q (i+1) = d := by simp [q]; ring
    have h := congrArg Real.cos hq
    rw [Real.cos_sub] at h
    linarith only [h]

/-- Any feasible scalar path must cover the angle between its initial and
terminal unit vectors in r steps of length at most arccos s. -/
theorem ScalarConePath.le_cos_coneAngle {r : ℕ} {s : ℝ} (hs : 0 ≤ s)
    (p : ScalarConePath r 1 s) : s ≤ Real.cos (coneAngle r) := by
  let q (i : ℕ) := Real.arccos (p.x i)
  let d := Real.arccos s
  have hd : 0 ≤ d := Real.arccos_nonneg _
  have hq (i : ℕ) (hi : i ≤ r) : q i ≤ Real.pi/2 :=
    Real.arccos_le_pi_div_two.mpr (p.xpos i hi)
  have hu (i : ℕ) (hi : i ≤ r) : p.x i ≤ 1 := by
    nlinarith only [p.unit i hi,sq_nonneg (p.x i-1),sq_nonneg (p.a i)]
  have hc (i : ℕ) (hi : i ≤ r) : Real.cos (q i) = p.x i :=
    Real.cos_arccos (by linarith [p.xpos i hi]) (hu i hi)
  have hsin (i : ℕ) (hi : i ≤ r) : Real.sin (q i) = p.a i := by
    change Real.sin (Real.arccos (p.x i)) = p.a i
    rw [Real.sin_arccos,show 1-(p.x i)^2=(p.a i)^2 by linarith only [p.unit i hi]]
    exact Real.sqrt_sq (p.apos i hi)
  have hsle : s ≤ 1 := by nlinarith only [p.base,p.unit 0 (Nat.zero_le _),sq_nonneg (p.x 0)]
  have hcd : Real.cos d = s := Real.cos_arccos (by linarith) hsle
  have heq : 2*q 0 = Real.pi-d := by
    apply Real.strictAntiOn_cos.injOn
    · exact ⟨by linarith [Real.arccos_nonneg (p.x 0)],by linarith [hq 0 (Nat.zero_le r)]⟩
    · exact ⟨by linarith [Real.arccos_le_pi s],by linarith⟩
    · rw [Real.cos_two_mul,hc 0 (Nat.zero_le _),Real.cos_pi_sub,hcd]
      linarith only [p.base,p.unit 0 (Nat.zero_le _)]
  have step (i : ℕ) (hi : i < r) : q i ≤ q (i+1)+d := by
    have hij : i+1 ≤ r := hi
    by_contra! hf
    have hlt := Real.cos_lt_cos_of_nonneg_of_le_pi hd
      (by linarith [hq i hi.le,Real.arccos_nonneg (p.x (i+1)),Real.pi_pos] :
        q i-q (i+1) ≤ Real.pi) (by linarith : d < q i-q (i+1))
    rw [hcd,Real.cos_sub,hc i hi.le,hc (i+1) hij,hsin i hi.le,hsin (i+1) hij] at hlt
    linarith only [p.step i hi,hlt]
  have total : ∀ i : ℕ, i ≤ r → q 0 ≤ q i+(i:ℝ)*d := by
    intro i; induction i with
    | zero => intro _; simp
    | succ i ih =>
      intro hi
      have hm := ih (show i ≤ r by omega)
      have hn := step i (by omega)
      rw [Nat.cast_succ]
      linarith
  have final := total r le_rfl
  have hap : q r = 0 := by
    change Real.arccos (p.x r) = 0
    rw [p.apex_x,Real.arccos_one]
  rw [hap,zero_add] at final
  have hab : coneAngle r ≤ d := by
    apply (div_le_iff₀ (by positivity : 0 < 2*(r:ℝ)+1)).2
    linarith only [heq,final]
  rw [← hcd]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (coneAngle_pos r).le (Real.arccos_le_pi _) hab

/-- Closed formula for every finite input graph with complementary theta two. -/
theorem theta_at_two_all_heights {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    (ht : LovaszTheta.theta Gᶜ = 2) {r : ℕ} (hr : 0 < r) :
    LovaszTheta.theta (generalizedGraph r G)ᶜ = 1+1/Real.cos (coneAngle r) := by
  have h := cone_scalar_optimum G hr (show 1 < LovaszTheta.theta Gᶜ by linarith)
  rw [ht] at h
  norm_num only [sub_self, Nat.reduceSub, show (2:ℝ)-1=1 by norm_num, div_one] at h
  let u := 1/(LovaszTheta.theta (generalizedGraph r G)ᶜ-1)
  have hu : u = Real.cos (coneAngle r) := by
    obtain ⟨p⟩ := h.1.2
    exact le_antisymm (p.le_cos_coneAngle h.1.1.le) (h.2 ⟨angle_cos_pos hr,⟨circularPath r⟩⟩)
  have hpos : 0 < LovaszTheta.theta (generalizedGraph r G)ᶜ-1 := by
    linarith only [two_le_theta_compl_cone G hr]
  have eqn := (div_eq_iff hpos.ne').1 hu
  have ee : 1/Real.cos (coneAngle r) = LovaszTheta.theta (generalizedGraph r G)ᶜ-1 := by
    apply (div_eq_iff (angle_cos_pos hr).ne').2
    linarith only [eqn]
  linarith

end MycielskiTheta
