module

public import AngleAdvance
import all AngleAdvance
public import Optimality
import all Optimality
public import Coloring
import all Coloring

@[expose] public section

noncomputable section
namespace MycielskiTheta
namespace AngularPath

def start (b s : ℝ) := Real.arcsin (Real.sqrt ((b-s)/(1+b)))
def walk (b s : ℝ) : ℕ → ℝ
  | 0 => start b s
  | n+1 => advance b s (walk b s n)

theorem start_mem (b s : ℝ) : Quarter (start b s) :=
  ⟨Real.arcsin_nonneg.mpr (Real.sqrt_nonneg _), Real.arcsin_le_pi_div_two _⟩

theorem walk_mem (b s : ℝ) : ∀ n, Quarter (walk b s n)
  | 0 => start_mem _ _
  | n+1 => advance_mem _ _ (walk_mem b s n)

theorem walk_mono {b : ℝ} (hb : 0 < b) (hb' : b ≤ 1) (s : ℝ) : Monotone (walk b s) :=
  monotone_nat_of_le_succ (fun n => le_advance hb hb' s (walk_mem b s n))

theorem sin_mono {x y : ℝ} (hx : Quarter x) (hy : Quarter y) (h : x ≤ y) :
    Real.sin x ≤ Real.sin y := Real.sin_le_sin_of_le_of_le_pi_div_two
    (by linarith [hx.1,Real.pi_pos]) hy.2 h

theorem continuous_walk {b : ℝ} (hb : 0 < b) (hb' : b ≤ 1) (n : ℕ) :
    Continuous (fun s => walk b s n) := by
  induction n with
  | zero => unfold walk start; fun_prop
  | succ n ih => exact continuous_walk_step hb hb' _ ih

theorem walk_at_b {b : ℝ} (hb : 0 < b) (n : ℕ) : walk b b n = 0 := by
  induction n with
  | zero => simp [walk,start]
  | succ n ih =>
    simp [walk,ih,advance,phase,radius, Real.sqrt_sq hb.le, hb.ne', min_eq_right
      (show (0:ℝ) ≤ Real.pi/2 by positivity)]

theorem sin_start {b s : ℝ} (hb : 0 < b) (hs : 0 ≤ s) (hsb : s ≤ b) :
    Real.sin (start b s) = Real.sqrt ((b-s)/(1+b)) := by
  have den : 0 < 1+b := by linarith
  have hh : (b-s)/(1+b) ≤ 1 := (div_le_one den).2 (by linarith)
  exact Real.sin_arcsin (by linarith [Real.sqrt_nonneg ((b-s)/(1+b))])
    (by have := Real.sqrt_le_sqrt hh; simpa using this)

/-- A zero of the terminal residual lies strictly between zero and b. -/
theorem exists_terminal {b : ℝ} (hb : 0 < b) (hb' : b ≤ 1) (n : ℕ) :
    ∃ s : ℝ, 0 < s ∧ s < b ∧ Real.sin (walk b s n) = s := by
  let f (s : ℝ) := Real.sin (walk b s n)-s
  have hyper : 0 < f 0 := by
    have hi := sin_mono (walk_mem b 0 0) (walk_mem b 0 n) (walk_mono hb hb' 0 (Nat.zero_le n))
    have hs : Real.sin (walk b 0 0) = Real.sqrt ((b-0)/(1+b)) := sin_start hb le_rfl hb.le
    have hp : 0 < Real.sqrt ((b-0)/(1+b)) := by rw [sub_zero]; positivity
    dsimp only [f]
    linarith only [hi,hs,hp]
  have hypo : f b < 0 := by simp [f,walk_at_b hb, hb]
  have hc : Continuous f := (Real.continuous_sin.comp (continuous_walk hb hb' n)).sub continuous_id
  obtain ⟨s,hs,root⟩ := intermediate_value_Icc' hb.le hc.continuousOn
    (show (0:ℝ) ∈ Set.Icc (f b) (f 0) from ⟨hypo.le,hyper.le⟩)
  have hs0 : 0 < s := lt_of_le_of_ne hs.1 (by intro he; subst s; linarith)
  have hsb : s < b := lt_of_le_of_ne hs.2 (by intro he; subst b; linarith)
  exact ⟨s,hs0,hsb,sub_eq_zero.mp root⟩

end AngularPath

/-- Every adjacent scalar product, including the final step to the apex,
is attained with equality along a nondecreasing quarter-circle path. -/
structure SaturatedPath (r : ℕ) (b s : ℝ) extends ScalarConePath r b s where
  increasing : ∀ i, i < r → x i ≤ x (i+1)
  tight : ∀ i, i < r → x i*x (i+1) + b*a i*a (i+1) = s

open AngularPath

/-- For every positive height and 0<b≤1 there is an interior saturated path. -/
theorem exists_saturated_path {b : ℝ} (hb : 0 < b) (hb' : b ≤ 1) (n : ℕ) :
    ∃ s, 0 < s ∧ s < b ∧ Nonempty (SaturatedPath (n+1) b s) := by
  obtain ⟨s, hs, hsb, hlast⟩ := exists_terminal hb hb' n
  let u := walk b s
  let x (i : ℕ) := if i≤n then Real.sin (u i) else 1
  let a (i : ℕ) := if i≤n then Real.cos (u i) else 0
  have ht (i : ℕ) (hi : i ≤ n) : u i < Real.pi/2 := by
    refine lt_of_le_of_ne (walk_mem b s i).2 ?_
    intro he
    have h := sin_mono (walk_mem b s i) (walk_mem b s n) (walk_mono hb hb' s hi)
    change Real.sin (u i) ≤ _ at h
    rw [he,Real.sin_pi_div_two,hlast] at h
    linarith
  have tight (i : ℕ) (hi : i < n+1) : x i*x (i+1) + b*a i*a (i+1)=s := by
    by_cases hh : i<n
    · simp only [x,a,if_pos hh.le,if_pos (show i+1≤n from hh)]
      have eqn : u (i+1) = advance b s (u i) := by simp [u,walk]
      rw [eqn]
      exact
        saturated hb hb' hs.le hsb.le (walk_mem b s i) (ht (i+1) hh)
    · have he : i=n := by omega
      subst i
      simpa [x,a,u] using hlast
  refine ⟨s,hs,hsb,⟨{
    x := x
    a := a
    xpos := ?_
    apos := ?_
    unit := ?_
    base := ?_
    apex_x := ?_
    apex_a := ?_
    step := fun i hi => (tight i hi).ge
    increasing := ?_
    tight := tight }⟩⟩
  · intro i _; by_cases h : i≤n <;> simp [x,h,u,sin_nonneg (walk_mem b s i)]
  · intro i _; by_cases h : i≤n <;> simp [a,h,u,cos_nonneg (walk_mem b s i)]
  · intro i _; by_cases h : i≤n <;> simp [x,a,h,Real.sin_sq_add_cos_sq]
  · simp only [x,a,if_pos (Nat.zero_le n)]
    have hsin := sin_start hb hs.le hsb.le
    have hsq := Real.sq_sqrt (div_nonneg (sub_nonneg.mpr hsb.le) (by linarith : 0 ≤ 1+b))
    have hx : Real.sin (u 0)^2=(b-s)/(1+b) := by
      change Real.sin (start b s)^2 = _
      rw [hsin,hsq]
    have hp := (eq_div_iff (by linarith : 1+b ≠ 0)).1 hx
    nlinarith only [hp,congrArg (fun t : ℝ => b*t) (Real.sin_sq_add_cos_sq (u 0))]
  · simp [x]
  · simp [a]
  · intro i hi
    by_cases hh : i<n
    · simpa only [x,u,if_pos hh.le,if_pos (show i+1≤n from hh)] using
        sin_mono (walk_mem b s i) (walk_mem b s (i+1)) (walk_mono hb hb' s (Nat.le_succ i))
    · have he : i=n := by omega
      subst i
      simp [x,Real.sin_le_one]

end MycielskiTheta
