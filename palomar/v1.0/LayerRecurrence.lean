module

public import AngleOptimal
import all AngleOptimal

@[expose] public section

noncomputable section
namespace MycielskiTheta

/-- Subtraction of the two quadratic equations for the preceding and
following amplitudes. Distinct roots give their sum by Viète's formula. -/
theorem layer_vieta {b s x a y c z d : ℝ} (hb : 0 < b) (hb' : b ≤ 1)
    (hx : x^2+a^2=1) (hy : y^2+c^2=1) (hz : z^2+d^2=1)
    (prev : x*y+b*a*c=s) (next : x*z+b*a*d=s) (hne : y ≠ z) :
    z = 2*s*x/(b^2+(1-b^2)*x^2)-y := by
  let D := b^2+(1-b^2)*x^2
  have hb2 : b^2 ≤ 1 := by simpa using pow_le_pow_left₀ hb.le hb' 2
  have hD : 0 < D := add_pos_of_pos_of_nonneg (sq_pos_of_pos hb)
    (mul_nonneg (sub_nonneg.mpr hb2) (sq_nonneg x))
  have isroot (w e : ℝ) (hu : w^2+e^2=1) (ht : x*w+b*a*e=s) :
      D*w^2 - 2*s*x*w + s^2 - b^2*(1-x^2) = 0 := by
    have h : s-x*w=b*a*e := by linarith only [ht]
    have hp := congrArg (fun k : ℝ => k^2) h
    change (s-x*w)^2=(b*a*e)^2 at hp
    rw [mul_pow,mul_pow,show a^2=1-x^2 by linarith,show e^2=1-w^2 by linarith] at hp
    dsimp only [D]; nlinarith only [hp]
  have hf : (y-z)*(D*(z+y)-2*s*x)=0 := by
    linear_combination (isroot y c hy prev) - (isroot z d hz next)
  have sum := (mul_eq_zero.mp hf).resolve_left (sub_ne_zero.mpr hne)
  change z = 2*s*x/D-y
  apply eq_sub_of_add_eq
  apply (eq_div_iff hD.ne').2
  nlinarith only [sum]

/-- At an interior saturated parameter every step increases strictly,
including the final step reaching the apex. -/
theorem SaturatedPath.lt_succ {r : ℕ} {b s : ℝ} (p : SaturatedPath r b s)
    (hb : b ≤ 1) (hs : s < b) {i : ℕ} (hi : i < r) :
    p.x i < p.x (i+1) := by
  refine lt_of_le_of_ne (p.increasing i hi) ?_
  intro he
  have hc : (p.a i)^2=(p.a (i+1))^2 := by
    have h := p.unit i hi.le
    rw [he] at h
    linarith only [h,p.unit (i+1) hi]
  have ha : p.a i=p.a (i+1) := by
    calc
      _ = Real.sqrt ((p.a i)^2) := (Real.sqrt_sq (p.apos i hi.le)).symm
      _ = _ := by rw [hc,Real.sqrt_sq (p.apos (i+1) hi)]
  have tight := p.tight i hi
  rw [← he,← ha] at tight
  nlinarith only [tight,hs,congrArg (fun z : ℝ => b*z) (p.unit i hi.le),
    mul_nonneg (sub_nonneg.mpr hb) (sq_nonneg (p.x i))]

/-- The first recurrence uses the reflected starting point as its
predecessor, with unchanged second amplitude. -/
theorem SaturatedPath.first_recurrence {r : ℕ} {b s : ℝ} (p : SaturatedPath r b s)
    (hr : 0 < r) (hb : 0 < b) (hb' : b ≤ 1) (hs : s < b) :
    p.x 1 = 2*s*p.x 0/(b^2+(1-b^2)*(p.x 0)^2)-(-p.x 0) := by
  refine layer_vieta (a := p.a 0) (c := p.a 0) (d := p.a 1) hb hb'
    (p.unit 0 (Nat.zero_le _)) ?_ (p.unit 1 hr) ?_ (p.tight 0 hr) ?_
  · simpa using p.unit 0 (Nat.zero_le _)
  · nlinarith only [p.base]
  · have h := p.lt_succ hb' hs hr
    have h0 := p.xpos 0 (Nat.zero_le _)
    change p.x 0 < p.x 1 at h
    linarith

/-- The rational recurrence on consecutive amplitudes, through the apex. -/
theorem SaturatedPath.recurrence {r : ℕ} {b s : ℝ} (p : SaturatedPath r b s)
    (hb : 0 < b) (hb' : b ≤ 1) (hs : s < b) {i : ℕ} (hi : i+1 < r) :
    p.x (i+2) = 2*s*p.x (i+1)/(b^2+(1-b^2)*(p.x (i+1))^2)-p.x i := by
  have hi0 : i < r := by omega
  refine layer_vieta (a := p.a (i+1)) (c := p.a i) (d := p.a (i+2)) hb hb'
    (p.unit (i+1) hi.le) (p.unit i hi0.le) (p.unit (i+2) hi) ?_ (p.tight (i+1) hi) ?_
  · nlinarith only [p.tight i hi0]
  · exact ((p.lt_succ hb' hs hi0).trans (p.lt_succ hb' hs hi)).ne

/-- The scalar SDP maximum admits a strictly increasing trajectory
satisfying the rational recurrence, with reflected initial predecessor. -/
theorem exists_optimal_recurrence {r : ℕ} (hr : 0 < r) {b : ℝ} (hb : 0 < b) (hb' : b ≤ 1) :
    ∃ s, IsGreatest {u : ℝ | 0 < u ∧ Nonempty (ScalarConePath r b u)} s ∧
      ∃ p : SaturatedPath r b s,
        (∀ i, i < r → p.x i < p.x (i+1)) ∧
        p.x 1 = 2*s*p.x 0/(b^2+(1-b^2)*(p.x 0)^2)-(-p.x 0) ∧
        ∀ i, i+1 < r → p.x (i+2) =
          2*s*p.x (i+1)/(b^2+(1-b^2)*(p.x (i+1))^2)-p.x i := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hr)
  obtain ⟨s,hs,hsb,⟨p⟩⟩ := exists_saturated_path hb hb' n
  refine ⟨s,⟨⟨hs,⟨p.toScalarConePath⟩⟩,?_⟩,p,
    fun i hi => p.lt_succ hb' hsb hi,p.first_recurrence hr hb hb' hsb,
    fun i hi => p.recurrence hb hb' hsb hi⟩
  rintro t ⟨_,⟨v⟩⟩
  exact p.bounds v hb.le hb' hsb

end MycielskiTheta
