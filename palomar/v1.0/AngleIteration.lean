module

public import AngleMap
import all AngleMap
public import ConeBlocks
import all ConeBlocks
public import Optimality
import all Optimality

@[expose] public section

noncomputable section
namespace MycielskiTheta

/-- Raising the current amplitude cannot lower its maximal feasible
successor. Clamping a feasible pair realizes at least the old successor. -/
theorem furthestAmplitude_monotoneOn {b s : ℝ} (hb : 0 < b) (hb' : b ≤ 1)
    (hs : 0 ≤ s) (hsb : s ≤ b) :
    MonotoneOn (furthestAmplitude b s) (Set.Icc 0 1) := by
  intro x hx z hz hxz
  let y := furthestAmplitude b s x
  have hy := (furthestAmplitude_greatest hb hb' hs hsb hx).1
  have hyz : max y z ∈ Set.Icc (0:ℝ) 1 :=
    ⟨(hy.1.1.trans (le_max_left _ _)),max_le hy.1.2 hz.2⟩
  have hc := clamp_circle_link hb.le hb' hsb hx hy.1 hz hy.2
  rw [max_eq_right hxz] at hc
  exact (le_max_left y z).trans ((furthestAmplitude_greatest hb hb' hs hsb hz).2 ⟨hyz,hc⟩)

/-- Greedy amplitudes, starting with the forced layer-zero coordinate. -/
def greedyAmplitude (b s : ℝ) : ℕ → ℝ
  | 0 => Real.sqrt ((b-s)/(1+b))
  | n+1 => furthestAmplitude b s (greedyAmplitude b s n)

private theorem greedy_in_range {b s : ℝ} (hb : 0 < b) (hb' : b ≤ 1)
    (hs : 0 ≤ s) (hsb : s ≤ b) :
    ∀ n, greedyAmplitude b s n ∈ Set.Icc (0:ℝ) 1
  | 0 => by
    have hlo : (b-s)/(1+b) ≤ 1 := (div_le_one (by linarith : 0 < 1+b)).2 (by linarith)
    exact ⟨Real.sqrt_nonneg _,by simpa only [greedyAmplitude, Real.sqrt_one] using Real.sqrt_le_sqrt hlo⟩
  | n+1 => (furthestAmplitude_greatest hb hb' hs hsb (greedy_in_range hb hb' hs hsb n)).1.1

/-- A height n+1 is feasible exactly when n evaluations of the algebraic
successor reach the apex threshold. The test includes both endpoint slopes. -/
theorem scalar_path_iff_greedy {b s : ℝ} (hb : 0 < b) (hb' : b ≤ 1)
    (hs : 0 ≤ s) (hsb : s ≤ b) (n : ℕ) :
    Nonempty (ScalarConePath (n+1) b s) ↔ s ≤ greedyAmplitude b s n := by
  have den : 0 < 1+b := by linarith
  have hy := greedy_in_range hb hb' hs hsb
  constructor
  · rintro ⟨p⟩
    have px (i : ℕ) (hi : i ≤ n+1) : p.x i ∈ Set.Icc (0:ℝ) 1 :=
      ⟨p.xpos i hi,by nlinarith only [p.unit i hi,sq_nonneg (p.a i),sq_nonneg (p.x i-1)]⟩
    have pa (i : ℕ) (hi : i ≤ n+1) : Real.sqrt (1-(p.x i)^2)=p.a i := by
      rw [show 1-(p.x i)^2=(p.a i)^2 by linarith only [p.unit i hi],Real.sqrt_sq (p.apos i hi)]
    have start : (p.x 0)^2 = (b-s)/(1+b) := by
      apply (eq_div_iff den.ne').2
      nlinarith only [p.base,congrArg (fun z:ℝ => b*z) (p.unit 0 (Nat.zero_le _))]
    have dom : ∀ i, i ≤ n → p.x i ≤ greedyAmplitude b s i := by
      intro i
      induction i with
      | zero =>
        intro _
        change p.x 0 ≤ Real.sqrt ((b-s)/(1+b))
        rw [← start,Real.sqrt_sq (p.xpos 0 (Nat.zero_le _))]
      | succ i ih =>
        intro hi
        have hstep := p.step i (by omega)
        have bound := (furthestAmplitude_greatest hb hb' hs hsb (px i (by omega))).2
          (show p.x (i+1) ∈ {y : ℝ | y ∈ Set.Icc 0 1 ∧
            s ≤ p.x i*y+b*Real.sqrt (1-(p.x i)^2)*Real.sqrt (1-y^2)}
            from ⟨px _ (by omega),by rwa [pa i (by omega),pa (i+1) (by omega)]⟩)
        exact bound.trans (furthestAmplitude_monotoneOn hb hb' hs hsb
          (px i (by omega)) (hy i) (ih (by omega)))
    have last := p.step n (Nat.lt_succ_self n)
    rw [p.apex_x,p.apex_a,mul_one,mul_zero,add_zero] at last
    exact last.trans (dom n le_rfl)
  · intro reach
    let x (i : ℕ) := if i≤n then greedyAmplitude b s i else 1
    let a (i : ℕ) := Real.sqrt (1-(x i)^2)
    have xm i : x i ∈ Set.Icc (0:ℝ) 1 := by
      by_cases h : i≤n
      · simpa only [x,if_pos h] using hy i
      · simp [x,h]
    have aux i : (a i)^2 = 1-(x i)^2 := Real.sq_sqrt (sub_nonneg.mpr
      (by simpa using pow_le_pow_left₀ (xm i).1 (xm i).2 2))
    have x0 : (x 0)^2=(b-s)/(1+b) := by
      simp only [x,if_pos (Nat.zero_le n),greedyAmplitude]
      exact Real.sq_sqrt (div_nonneg (sub_nonneg.mpr hsb) den.le)
    refine ⟨⟨x, a, (fun i _ => (xm i).1), (fun i _ => Real.sqrt_nonneg _),
      (fun i _ => by linarith only [aux i]), ?_, ?_, ?_, ?_⟩⟩
    · have h := (eq_div_iff den.ne').1 x0
      nlinarith only [h,congrArg (fun z:ℝ => b*z) (aux 0)]
    · simp [x]
    · simp [a,x]
    · intro i hi
      by_cases h : i<n
      · have hstep := (furthestAmplitude_greatest hb hb' hs hsb (hy i)).1.2
        simpa only [a,x,if_pos h.le,if_pos (show i+1≤n from h),greedyAmplitude] using hstep
      · have he : i = n := by omega
        subst i
        simpa [a,x] using reach

end MycielskiTheta
