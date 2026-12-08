module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-! A scalar optimality certificate. A saturated increasing path
bounds every feasible path, including paths coming from weak colorings. -/

noncomputable section

namespace MycielskiTheta

structure SaturatedThree (b s : ℝ) where
  x₀ : ℝ
  x₁ : ℝ
  a₀ : ℝ
  a₁ : ℝ
  a₂ : ℝ
  nonneg_x₀ : 0 ≤ x₀
  nonneg_x₁ : 0 ≤ x₁
  nonneg_a₀ : 0 ≤ a₀
  nonneg_a₁ : 0 ≤ a₁
  nonneg_a₂ : 0 ≤ a₂
  unit₀ : x₀^2+a₀^2=1
  unit₁ : x₁^2+a₁^2=1
  unit₂ : s^2+a₂^2=1
  base : x₀^2-b*a₀^2 = -s
  step₀ : x₀*x₁+b*a₀*a₁=s
  step₁ : x₁*s+b*a₁*a₂=s
  order₀ : x₀ ≤ x₁
  order₁ : x₁ ≤ s

structure FeasibleThree (b σ : ℝ) where
  x₀ : ℝ
  x₁ : ℝ
  x₂ : ℝ
  a₀ : ℝ
  a₁ : ℝ
  a₂ : ℝ
  nonneg_x₀ : 0 ≤ x₀
  nonneg_x₁ : 0 ≤ x₁
  nonneg_x₂ : 0 ≤ x₂
  nonneg_a₀ : 0 ≤ a₀
  nonneg_a₁ : 0 ≤ a₁
  nonneg_a₂ : 0 ≤ a₂
  unit₀ : x₀^2+a₀^2=1
  unit₁ : x₁^2+a₁^2=1
  unit₂ : x₂^2+a₂^2=1
  base : x₀^2-b*a₀^2 ≤ -σ
  step₀ : σ ≤ x₀*x₁+b*a₀*a₁
  step₁ : σ ≤ x₁*x₂+b*a₁*a₂
  apex : σ ≤ x₂

private def altitude (x : ℝ) : ℝ := Real.sqrt (1-x^2)
private def link (b x y : ℝ) : ℝ := x*y + b*altitude x*altitude y

private theorem altitude_nonneg (x : ℝ) : 0 ≤ altitude x := Real.sqrt_nonneg _
private theorem altitude_sq {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) :
    (altitude x)^2 = 1-x^2 := by
  apply Real.sq_sqrt
  nlinarith only [mul_nonneg hx.1 (sub_nonneg.mpr hx.2), hx.2]

private theorem circle_alt {x a : ℝ} (ha : 0 ≤ a) (h : x^2+a^2=1) :
    altitude x = a := by
  unfold altitude
  rw [show 1-x^2 = a^2 by linarith]
  exact Real.sqrt_sq ha

private theorem circle_mem {x a : ℝ} (hx : 0 ≤ x) (h : x^2+a^2=1) :
    x ∈ Set.Icc (0:ℝ) 1 := ⟨hx, by nlinarith only [h, sq_nonneg a, sq_nonneg (x-1)]⟩

private theorem link_self {b x : ℝ} (hb : b ≤ 1) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    b ≤ link b x x := by
  have he : link b x x = x^2 + b*(altitude x)^2 := by unfold link; ring
  rw [he, altitude_sq hx]
  nlinarith only [mul_nonneg (sub_nonneg.mpr hb) (sq_nonneg x)]

/-- Every strict superlevel set of a linear functional with nonnegative
second coefficient on the upper unit semicircle is an interval. -/
private theorem chord {x y z L K s : ℝ} (hk : 0 ≤ K)
    (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1)
    (hz : z ∈ Set.Icc (0:ℝ) 1) (hxy : x ≤ y) (hyz : y ≤ z)
    (hl : s < L*x+K*altitude x) (hr : s < L*z+K*altitude z) :
    s < L*y+K*altitude y := by
  by_cases h : x = z
  · have e : y=x := by linarith
    simpa only [e] using hl
  have hzx : 0 < z-x := sub_pos.mpr (lt_of_le_of_ne (hxy.trans hyz) h)
  let p := (z-y)/(z-x)
  let q := (y-x)/(z-x)
  have hp : 0 ≤ p := div_nonneg (sub_nonneg.mpr hyz) hzx.le
  have hq : 0 ≤ q := div_nonneg (sub_nonneg.mpr hxy) hzx.le
  have hpq : p+q=1 := by dsimp [p,q]; field_simp [hzx.ne'] <;> ring
  have hcoord : p*x+q*z=y := by dsimp [p,q]; field_simp [hzx.ne'] <;> ring
  have hi : (p*x+q*z)^2 + (p*altitude x+q*altitude z)^2 +
      p*q*((x-z)^2+(altitude x-altitude z)^2) =
      (p+q)*(p*(x^2+(altitude x)^2)+q*(z^2+(altitude z)^2)) := by ring
  have ux : x^2+(altitude x)^2=1 := by rw [altitude_sq hx]; ring
  have uz : z^2+(altitude z)^2=1 := by rw [altitude_sq hz]; ring
  rw [hcoord, ux, uz] at hi
  simp only [mul_one, hpq, one_mul] at hi
  have rem := mul_nonneg (mul_nonneg hp hq)
    (add_nonneg (sq_nonneg (x-z)) (sq_nonneg (altitude x-altitude z)))
  have hm : p*altitude x+q*altitude z ≤ altitude y := by
    by_contra! hlt
    have hpos : 0 < p*altitude x+q*altitude z + altitude y := by
      linarith only [altitude_nonneg y, hlt]
    nlinarith only [mul_pos (sub_pos.mpr hlt) hpos, altitude_sq hy, hi, rem]
  let m := min (L*x+K*altitude x) (L*z+K*altitude z)
  calc
    s < m := lt_min hl hr
    _ = p*m+q*m := by rw [← add_mul, hpq, one_mul]
    _ ≤ p*(L*x+K*altitude x)+q*(L*z+K*altitude z) :=
      add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) hp)
        (mul_le_mul_of_nonneg_left (min_le_right _ _) hq)
    _ = L*y+K*(p*altitude x+q*altitude z) := by rw [← hcoord]; ring
    _ ≤ L*y+K*altitude y := add_le_add le_rfl (mul_le_mul_of_nonneg_left hm hk)

private theorem link_chord {b s x y z v : ℝ} (hb : 0 ≤ b)
    (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1)
    (hz : z ∈ Set.Icc (0:ℝ) 1) (hxy : x ≤ y) (hyz : y ≤ z)
    (h₁ : s < link b x v) (h₂ : s < link b z v) : s < link b y v := by
  let K := b*altitude v
  have hK : 0 ≤ K := mul_nonneg hb (altitude_nonneg _)
  have eqn (u : ℝ) : link b u v = v*u + K*altitude u := by dsimp [link,K]; ring
  rw [eqn] at h₁ h₂ ⊢
  exact chord hK hx hy hz hxy hyz h₁ h₂

private theorem link_comm (b x y : ℝ) : link b x y = link b y x := by unfold link; ring

/-- Raising both layer coordinates to a common floor preserves a weak
link and allows the relaxed base constraint to be made exact. -/
theorem clamp_circle_link {b s x y c : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1)
    (hs : s ≤ b) (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1)
    (hc : c ∈ Set.Icc (0:ℝ) 1)
    (h : s ≤ x*y + b*Real.sqrt (1-x^2)*Real.sqrt (1-y^2)) :
    s ≤ max x c * max y c + b*Real.sqrt (1-(max x c)^2)*Real.sqrt (1-(max y c)^2) := by
  change s ≤ link b x y at h
  change s ≤ link b (max x c) (max y c)
  have mid {u v : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) (hv : v ∈ Set.Icc (0:ℝ) 1)
      (huc : u ≤ c) (hcv : c ≤ v) (huv : s ≤ link b u v) : s ≤ link b c v := by
    by_contra! hbad
    exact lt_irrefl _ (link_chord hb hu hc hv huc hcv (hbad.trans_le huv)
      (hbad.trans_le (hs.trans (link_self hb' hv))))
  rcases le_total x c with hxc | hcx <;> rcases le_total y c with hyc | hcy
  · simpa only [max_eq_right hxc,max_eq_right hyc] using hs.trans (link_self hb' hc)
  · simpa only [max_eq_right hxc,max_eq_left hcy] using mid hx hy hxc hcy h
  · rw [max_eq_left hcx,max_eq_right hyc,link_comm]
    exact mid hy hx hyc hcx (by rwa [link_comm])
  · simpa only [max_eq_left hcx,max_eq_left hcy] using h

/-- A feasible step strictly above a saturated target cannot overtake
the increasing saturated step. -/
private theorem compare_step {b s x y u v : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1)
    (hs : s < b) (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1)
    (hu : u ∈ Set.Icc (0:ℝ) 1) (hv : v ∈ Set.Icc (0:ℝ) 1)
    (hxu : x ≤ u) (huv : u ≤ v) (hstep : s < link b x y)
    (hsat : link b u v = s) : y ≤ v := by
  by_contra! hvy
  have huy := huv.trans hvy.le
  have mid := link_chord hb hx hu hy hxu huy hstep (hs.trans_le (link_self hb' hy))
  rw [link_comm b u y] at mid
  have rv := link_chord hb hu hv hy huv hvy.le (hs.trans_le (link_self hb' hu)) mid
  rw [link_comm b v u, hsat] at rv
  exact (lt_irrefl _ rv)

/-- Coordinate form of the comparison used to bound every step of an
arbitrary finite path by the corresponding saturated step. -/
theorem compare_circle_step {b s x y u v : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1)
    (hs : s < b) (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1)
    (hu : u ∈ Set.Icc (0:ℝ) 1) (hv : v ∈ Set.Icc (0:ℝ) 1)
    (hxu : x ≤ u) (huv : u ≤ v)
    (hstep : s < x*y + b*Real.sqrt (1-x^2)*Real.sqrt (1-y^2))
    (hsat : u*v + b*Real.sqrt (1-u^2)*Real.sqrt (1-v^2)=s) : y ≤ v :=
  compare_step hb hb' hs hx hy hu hv hxu huv hstep hsat

/-- A saturated increasing path realizes an upper bound for all feasible
three-layer programs, including the weaker inequality at the base. -/
theorem SaturatedThree.bounds_feasible {b s σ : ℝ} (p : SaturatedThree b s)
    (h : FeasibleThree b σ) (hb : 0 ≤ b) (hb' : b ≤ 1)
    (hs : 0 ≤ s) (hsb : s < b) : σ ≤ s := by
  by_contra! hlt
  have hp0 := circle_mem p.nonneg_x₀ p.unit₀
  have hp1 := circle_mem p.nonneg_x₁ p.unit₁
  have hp2 := circle_mem hs p.unit₂
  have hu0 := circle_mem h.nonneg_x₀ h.unit₀
  have hu1 := circle_mem h.nonneg_x₁ h.unit₁
  have hu2 := circle_mem h.nonneg_x₂ h.unit₂
  have first : h.x₀ ≤ p.x₀ := by
    by_contra! hx
    have hadd : 0 < h.x₀ + p.x₀ := by linarith only [p.nonneg_x₀, hx]
    have hdiff := mul_pos (sub_pos.mpr hx) hadd
    have diff : 0 < h.x₀^2-p.x₀^2 := by nlinarith only [hdiff]
    have h₁ := mul_nonneg hb diff.le
    have h₂ := congrArg (fun z : ℝ => b*z) p.unit₀
    have h₃ := congrArg (fun z : ℝ => b*z) h.unit₀
    nlinarith only [p.base, h.base, hlt, h₂, h₃, h₁, diff]
  have link1 : s < link b h.x₀ h.x₁ := by
    unfold link
    rw [circle_alt h.nonneg_a₀ h.unit₀, circle_alt h.nonneg_a₁ h.unit₁]
    exact hlt.trans_le h.step₀
  have link2 : s < link b h.x₁ h.x₂ := by
    unfold link
    rw [circle_alt h.nonneg_a₁ h.unit₁, circle_alt h.nonneg_a₂ h.unit₂]
    exact hlt.trans_le h.step₁
  have sat1 : link b p.x₀ p.x₁=s := by
    unfold link
    rw [circle_alt p.nonneg_a₀ p.unit₀, circle_alt p.nonneg_a₁ p.unit₁]
    exact p.step₀
  have sat2 : link b p.x₁ s=s := by
    unfold link
    rw [circle_alt p.nonneg_a₁ p.unit₁, circle_alt p.nonneg_a₂ p.unit₂]
    exact p.step₁
  have second := compare_step hb hb' hsb hu0 hu1 hp0 hp1 first p.order₀ link1 sat1
  have third := compare_step hb hb' hsb hu1 hu2 hp1 hp2 second p.order₁ link2 sat2
  exact (not_lt_of_ge (h.apex.trans third)) hlt

end MycielskiTheta
