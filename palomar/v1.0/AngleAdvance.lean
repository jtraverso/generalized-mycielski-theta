module

public import Angle
import all Angle
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

noncomputable section
namespace MycielskiTheta
namespace AngularPath

def radius (b u : ℝ) := Real.sqrt (Real.sin u^2 + (b*Real.cos u)^2)
def phase (b u : ℝ) := Real.arccos (b*Real.cos u/radius b u)
def advance (b s u : ℝ) := min (Real.pi/2) (phase b u + Real.arccos (s/radius b u))

theorem radius_sq (b u : ℝ) : radius b u^2 = Real.sin u^2 + (b*Real.cos u)^2 :=
  Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))

theorem radius_ge {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1) (u : ℝ) : b ≤ radius b u := by
  have hnon : 0 ≤ radius b u := Real.sqrt_nonneg _
  have hsin : Real.sin u^2 + Real.cos u^2 = 1 := Real.sin_sq_add_cos_sq u
  have hx : b^2 ≤ 1 := by simpa using pow_le_pow_left₀ hb hb' 2
  by_contra! hbad
  nlinarith only [mul_pos (sub_pos.mpr hbad) (by linarith : 0 < b+radius b u),
    radius_sq b u, mul_nonneg (sub_nonneg.mpr hx) (sq_nonneg (Real.sin u)),
    congrArg (fun z : ℝ => b^2*z) hsin]

theorem continuous_walk_step {b : ℝ} (hb : 0 < b) (hb' : b ≤ 1) (f : ℝ → ℝ) (hf : Continuous f) :
    Continuous (fun s => advance b s (f s)) := by
  have nz (s : ℝ) : radius b (f s) ≠ 0 := (hb.trans_le (radius_ge hb.le hb' _)).ne'
  unfold advance phase
  unfold radius at *
  fun_prop (disch := exact nz _)

def Quarter (u : ℝ) : Prop := u ∈ Set.Icc 0 (Real.pi/2)

theorem sin_nonneg {u : ℝ} (hu : Quarter u) : 0 ≤ Real.sin u :=
  Real.sin_nonneg_of_nonneg_of_le_pi hu.1 (by linarith [hu.2,Real.pi_pos])
theorem cos_nonneg {u : ℝ} (hu : Quarter u) : 0 ≤ Real.cos u :=
  Real.cos_nonneg_of_mem_Icc ⟨by linarith [hu.1,Real.pi_pos],hu.2⟩

theorem phase_cos {b u : ℝ} (hb : 0 < b) (hb' : b ≤ 1) (hu : Quarter u) :
    Real.cos (phase b u) = b*Real.cos u/radius b u := by
  have hr := hb.trans_le (radius_ge hb.le hb' u)
  have hrat : b*Real.cos u/radius b u ≤ 1 := by
    apply (div_le_one hr).2
    exact (mul_le_of_le_one_right hb.le (Real.cos_le_one _)).trans (radius_ge hb.le hb' u)
  exact Real.cos_arccos (by have := div_nonneg (mul_nonneg hb.le (cos_nonneg hu)) hr.le; linarith)
    hrat

theorem phase_sin {b u : ℝ} (hb : 0 < b) (hb' : b ≤ 1) (hu : Quarter u) :
    Real.sin (phase b u)*radius b u = Real.sin u := by
  have hr := hb.trans_le (radius_ge hb.le hb' u)
  have hc := (eq_div_iff hr.ne').1 (phase_cos hb hb' hu)
  have hss := Real.sin_sq_add_cos_sq (phase b u)
  have heq : (Real.sin (phase b u)*radius b u)^2 = (Real.sin u)^2 := by
    calc
      _ = (Real.sin (phase b u)^2+Real.cos (phase b u)^2)*radius b u^2 -
          (Real.cos (phase b u)*radius b u)^2 := by ring
      _ = _ := by rw [hss,one_mul,hc,radius_sq]; ring
  have hsin : 0 ≤ Real.sin (phase b u) := Real.sin_nonneg_of_nonneg_of_le_pi
    (Real.arccos_nonneg _) (Real.arccos_le_pi _)
  have hh : (Real.sin (phase b u)*radius b u - Real.sin u)*(Real.sin (phase b u)*radius b u+Real.sin u)=0 := by nlinarith only [heq]
  rcases mul_eq_zero.mp hh with hh | hh <;> linarith only [hh,mul_nonneg hsin hr.le,sin_nonneg hu]

theorem advance_mem (b s : ℝ) {u : ℝ} (_hu : Quarter u) : Quarter (advance b s u) :=
  ⟨le_min (by linarith [Real.pi_pos]) (add_nonneg (Real.arccos_nonneg _) (Real.arccos_nonneg _)),
   min_le_left _ _⟩

theorem le_advance {b u : ℝ} (hb : 0 < b) (hb' : b ≤ 1) (s : ℝ) (hu : Quarter u) :
    u ≤ advance b s u := by
  have hr := hb.trans_le (radius_ge hb.le hb' u)
  have he : u ≤ phase b u := by
    by_contra! hlt
    have hc := Real.cos_lt_cos_of_nonneg_of_le_pi (Real.arccos_nonneg _ : 0 ≤ phase b u)
      (by linarith [hu.2,Real.pi_pos]) hlt
    change Real.cos u < Real.cos (phase b u) at hc
    rw [phase_cos hb hb' hu] at hc
    have haux := (lt_div_iff₀ hr).1 hc
    nlinarith only [haux,mul_nonneg (cos_nonneg hu) (sub_nonneg.mpr (radius_ge hb.le hb' u))]
  exact le_min hu.2 (by linarith [Real.arccos_nonneg (s/radius b u)])

theorem saturated {b s u : ℝ} (hb : 0 < b) (hb' : b ≤ 1) (hs : 0 ≤ s) (hsb : s ≤ b)
    (hu : Quarter u) (hlt : advance b s u < Real.pi/2) :
    Real.sin u*Real.sin (advance b s u) + b*Real.cos u*Real.cos (advance b s u) = s := by
  have hr := hb.trans_le (radius_ge hb.le hb' u)
  have hratio := Real.cos_arccos (show -1 ≤ s/radius b u by have := div_nonneg hs hr.le; linarith)
    ((div_le_one hr).2 (hsb.trans (radius_ge hb.le hb' _)))
  have hstep : advance b s u = phase b u + Real.arccos (s/radius b u) := by
    exact min_eq_right (by by_contra! hf; simp [advance,min_eq_left hf.le] at hlt)
  have hdiff : advance b s u-phase b u=Real.arccos (s/radius b u) := by rw [hstep]; ring
  have hc := (eq_div_iff hr.ne').1 (phase_cos hb hb' hu)
  calc
    _ = radius b u * Real.cos (advance b s u-phase b u) := by
      rw [Real.cos_sub, ← phase_sin hb hb' hu, ← hc]; ring
    _ = s := by rw [hdiff,hratio]; field_simp

end AngularPath
end MycielskiTheta
