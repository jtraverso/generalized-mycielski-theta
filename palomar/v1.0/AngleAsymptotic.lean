module

public import Angle
import all Angle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

noncomputable section
namespace MycielskiTheta
open Filter Asymptotics
open scoped Topology

/-- The height-asymptotic equivalent of the complementary-theta increase for
every graph with input two. Both sides are functions of the integral height. -/
theorem theta_at_two_increment_asymptotic {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) (ht : LovaszTheta.theta Gᶜ = 2) :
    (fun r : ℕ => LovaszTheta.theta (generalizedGraph r G)ᶜ - 2)
      ~[atTop] (fun r : ℕ => Real.pi^2/(8*(r:ℝ)^2)) := by
  let u (r : ℕ) := coneAngle r/2
  let v (r : ℕ) := Real.pi/(4*(r:ℝ))
  have angleZero : Tendsto coneAngle atTop (𝓝 0) := by
    change Tendsto (fun r : ℕ => Real.pi/(2*(r:ℝ)+1)) atTop (𝓝 0)
    simpa [add_comm] using
      (tendsto_add_mul_div_add_mul_atTop_nhds Real.pi 1 0 (d := (2:ℝ)) (by norm_num))
  have halfZero : Tendsto u atTop (𝓝 0) := by
    simpa only [u,zero_div] using angleZero.div_const (2:ℝ)
  have hv : u ~[atTop] v := by
    apply isEquivalent_of_tendsto_one
    have hh := tendsto_add_mul_div_add_mul_atTop_nhds (0:ℝ) 1 2 (d := (2:ℝ)) (by norm_num)
    have hl : Tendsto (fun r : ℕ => (2*(r:ℝ))/(1+2*(r:ℝ))) atTop (𝓝 1) := by
      simpa using hh
    apply hl.congr'
    filter_upwards [eventually_ge_atTop (1:ℕ)] with r hr
    have hp : 0 < (r:ℝ) := by exact_mod_cast (show 0 < r by omega)
    have hd : 0 < 2*(r:ℝ)+1 := by positivity
    change (2*(r:ℝ))/(1+2*(r:ℝ)) = (Real.pi/(2*(r:ℝ)+1)/2)/(Real.pi/(4*(r:ℝ)))
    field_simp [Real.pi_ne_zero,hp.ne',hd.ne',show (1+2*(r:ℝ))≠0 by positivity] <;> ring
  have sine : (fun r => Real.sin (u r)) ~[atTop] v :=
    (Real.isEquivalent_sin.comp_tendsto halfZero).trans hv
  have cosine : (fun r => Real.cos (coneAngle r)) ~[atTop] (fun _ : ℕ => (1:ℝ)) := by
    apply (isEquivalent_const_iff_tendsto (by norm_num : (1:ℝ) ≠ 0)).2
    simpa only [Real.cos_zero, Function.comp_def] using Real.continuous_cos.continuousAt.tendsto.comp angleZero
  have two : (fun _ : ℕ => (2:ℝ)) ~[atTop] (fun _ => 2) := IsEquivalent.refl
  have h := (two.mul (sine.pow 2)).div cosine
  have hright : (fun r => 2*v r^2/1) =ᶠ[atTop] (fun r : ℕ => Real.pi^2/(8*(r:ℝ)^2)) := by
    filter_upwards with r
    change 2*v r^2/1 = Real.pi^2/(8*(r:ℝ)^2)
    by_cases hr : r=0
    · simp [v,hr]
    · have hn : (r:ℝ) ≠ 0 := by exact_mod_cast hr
      dsimp [v]; field_simp [hn] <;> ring
  apply (h.congr_right hright).congr_left
  filter_upwards [eventually_ge_atTop (1:ℕ)] with r hr
  have hpos : 0 < r := by omega
  have hc : 0 < Real.cos (coneAngle r) := by
    have den : (2:ℝ) < 2*(r:ℝ)+1 := by
      have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
      linarith
    have hsmall : coneAngle r < Real.pi/2 := by
      unfold coneAngle
      exact div_lt_div_of_pos_left Real.pi_pos (by norm_num) den
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos,coneAngle_pos r],hsmall⟩
  rw [theta_at_two_all_heights G ht hpos]
  change 2 * Real.sin (u r)^2 / Real.cos (coneAngle r) = 1+1/Real.cos (coneAngle r)-2
  have htrig : Real.cos (coneAngle r) = 1-2*Real.sin (u r)^2 := by
    have eqn : 2*u r = coneAngle r := by dsimp [u]; ring
    have hdouble := Real.cos_two_mul (u r)
    rw [eqn] at hdouble
    linarith only [hdouble,Real.sin_sq_add_cos_sq (u r)]
  field_simp [hc.ne'] <;> linarith only [htrig]

end MycielskiTheta
