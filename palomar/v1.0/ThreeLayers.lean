module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Three layers at input three

Exact scalar part of the generalized Mycielski calculation for
\(b=1/2\), equivalently \(t=3\). The admissible equation is the two-step
reachability equation with its positive denominators cleared.
This module does not assume a graph-theoretic interpretation of its root.
-/

noncomputable section

namespace GeneralizedMycielski.ThreeLayers

/-- Polynomial obtained from the three-layer equation at input three. -/
def sextic (s : ℝ) : ℝ :=
  81 * s ^ 6 - 30 * s ^ 5 - 9 * s ^ 4 + 36 * s ^ 3 - 9 * s ^ 2 - 6 * s + 1

/-- Radical equation on the branch \(1/\sqrt 5 < s < 1/2\). -/
def radicalEquation (s : ℝ) : Prop :=
  Real.sqrt ((1 - 2 * s) / 3) * (1 + 3 * s) * (1 + 3 * s ^ 2) =
    (1 - s) * (5 * s ^ 2 - 1)

/-- On the admissible branch, squaring introduces no spurious solution. -/
theorem radical_iff_sextic {s : ℝ} (hs : 0 < s) (hhalf : s < 1 / 2)
    (hbranch : 1 < 5 * s ^ 2) : radicalEquation s ↔ sextic s = 0 := by
  let u := Real.sqrt ((1 - 2 * s) / 3)
  let a := u * (1 + 3 * s) * (1 + 3 * s ^ 2)
  let c := (1 - s) * (5 * s ^ 2 - 1)
  have hu : u ^ 2 = (1 - 2 * s) / 3 := Real.sq_sqrt (by linarith)
  have ha : 0 ≤ a := by
    dsimp [a, u]
    positivity
  have hc : 0 ≤ c := mul_nonneg (by linarith) (by linarith)
  have identity : 3 * (a ^ 2 - c ^ 2) = -2 * (s + 1) * sextic s := by
    calc
      _ = 3 * (u ^ 2 * (1 + 3 * s) ^ 2 * (1 + 3 * s ^ 2) ^ 2 - c ^ 2) := by
        dsimp [a]
        ring
      _ = _ := by
        rw [hu]
        dsimp [c, sextic]
        ring
  change a = c ↔ sextic s = 0
  constructor
  · intro h
    rw [h, sub_self, mul_zero] at identity
    rcases mul_eq_zero.mp identity.symm with hbad | hroot
    · exact False.elim ((mul_ne_zero (by norm_num) (by linarith)) hbad)
    · exact hroot
  · intro h
    rw [h, mul_zero] at identity
    have hprod : (a - c) * (a + c) = 0 := by nlinarith only [identity]
    rcases mul_eq_zero.mp hprod with hh | hh <;> linarith

private theorem shifted_sextic (s : ℝ) :
    15625 * sextic s =
      81 * (5*s-2)^6 + 822 * (5*s-2)^5 + 3135 * (5*s-2)^4 +
      9660 * (5*s-2)^3 + 23415 * (5*s-2)^2 + 9102 * (5*s-2) - 11591 := by
  unfold sextic
  ring

/-- Positivity of the nonconstant shifted coefficients gives strict monotonicity. -/
theorem sextic_strictMono : StrictMonoOn sextic (Set.Ici (2 / 5 : ℝ)) := by
  intro x hx y _hy hxy
  change 2 / 5 ≤ x at hx
  have hp (k : ℕ) : (5*x-2)^k ≤ (5*y-2)^k :=
    pow_le_pow_left₀ (by linarith) (by linarith) k
  linarith only [shifted_sextic x, shifted_sextic y, hp 6, hp 5, hp 4, hp 3, hp 2, hxy]

def lower : ℝ := 49881898141492 / 100000000000000
def upper : ℝ := 49881898141493 / 100000000000000

theorem endpoint_signs : sextic lower < 0 ∧ 0 < sextic upper := by
  constructor <;> norm_num [sextic, lower, upper]

private theorem lower_pos : 0 < lower := by norm_num [lower]
private theorem lower_ray : (2 / 5 : ℝ) ≤ lower := by norm_num [lower]
private theorem upper_half : upper < 1 / 2 := by norm_num [upper]

/-- A real root lies strictly between the two rational endpoints. -/
theorem exists_isolated_root :
    ∃ s ∈ Set.Ioo lower upper, sextic s = 0 := by
  have hcont : Continuous sextic := by
    unfold sextic
    fun_prop
  have hbounds : lower ≤ upper := by norm_num [lower, upper]
  obtain ⟨s, hs, hroot⟩ := intermediate_value_Icc hbounds hcont.continuousOn
    (show (0 : ℝ) ∈ Set.Icc (sextic lower) (sextic upper) from
      ⟨endpoint_signs.1.le, endpoint_signs.2.le⟩)
  refine ⟨s, ⟨lt_of_le_of_ne hs.1 ?_, lt_of_le_of_ne hs.2 ?_⟩, hroot⟩
  · intro heq
    subst s
    exact (ne_of_lt endpoint_signs.1) hroot
  · intro heq
    subst s
    exact (ne_of_gt endpoint_signs.2) hroot

/-- The admissible branch has exactly one solution; this theorem refers to
the radical equation itself, not just to the polynomial after squaring. -/
theorem unique_admissible_root :
    ∃! s : ℝ, 0 < s ∧ s < 1 / 2 ∧ 1 < 5 * s ^ 2 ∧ radicalEquation s := by
  obtain ⟨s, hs, hroot⟩ := exists_isolated_root
  have hspos := lt_trans lower_pos hs.1
  have hshalf := lt_trans hs.2 upper_half
  have hsq : lower ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ lower_pos.le hs.1.le 2
  have hbranch : 1 < 5 * s ^ 2 := by
    have hl : (1 : ℝ) < 5 * lower ^ 2 := by norm_num [lower]
    linarith
  refine ⟨s, ⟨hspos, hshalf, hbranch, (radical_iff_sextic hspos hshalf hbranch).2 hroot⟩, ?_⟩
  rintro y ⟨hypos, hyhalf, hybranch, hyrad⟩
  have hyr : sextic y = 0 := (radical_iff_sextic hypos hyhalf hybranch).1 hyrad
  have hy : 2 / 5 ≤ y := by
    by_contra! hlt
    have hsqy := pow_le_pow_left₀ hypos.le hlt.le 2
    nlinarith
  exact sextic_strictMono.injOn hy (le_trans lower_ray hs.1.le) (hyr.trans hroot.symm)

/-- A rational interval for the transformed root \(1+1/s\). -/
theorem transformed_isolation {s : ℝ} (hs : s ∈ Set.Icc lower upper) :
    (300473525919851 : ℝ) / 100000000000000 < 1 + 1 / s ∧
      1 + 1 / s < (300473525919856 : ℝ) / 100000000000000 := by
  have hspos : 0 < s := lt_of_lt_of_le lower_pos hs.1
  have hu : 1 / upper ≤ 1 / s := one_div_le_one_div_of_le hspos hs.2
  have hl : 1 / s ≤ 1 / lower := one_div_le_one_div_of_le lower_pos hs.1
  have hu' : (300473525919851 : ℝ) / 100000000000000 < 1 + 1 / upper := by norm_num [upper]
  have hl' : 1 + 1 / lower < (300473525919856 : ℝ) / 100000000000000 := by norm_num [lower]
  constructor <;> linarith

/-- A single scalar certificate for the admissible three-layer equation at
input three, its sextic, and the reported numerical value. -/
theorem three_layer_scalar_certificate :
    ∃ s ∈ Set.Ioo lower upper, radicalEquation s ∧ sextic s = 0 ∧
      (300473525919851 : ℝ) / 100000000000000 < 1 + 1 / s ∧
      1 + 1 / s < (300473525919856 : ℝ) / 100000000000000 := by
  obtain ⟨s, hs, hroot⟩ := exists_isolated_root
  have hspos := lt_trans lower_pos hs.1
  have hshalf := lt_trans hs.2 upper_half
  have hsq : lower ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ lower_pos.le hs.1.le 2
  have hl : (1 : ℝ) < 5 * lower ^ 2 := by norm_num [lower]
  have hbranch : 1 < 5 * s ^ 2 := by linarith
  exact ⟨s, hs, (radical_iff_sextic hspos hshalf hbranch).2 hroot, hroot,
    transformed_isolation ⟨hs.1.le, hs.2.le⟩⟩

end GeneralizedMycielski.ThreeLayers
