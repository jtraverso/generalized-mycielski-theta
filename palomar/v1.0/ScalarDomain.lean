module

public import ScalarBlocks
import all ScalarBlocks

@[expose] public section

noncomputable section
open Set
namespace MycielskiTheta

/-- The transform on real inputs uses only the height and the scalar path
constraints. The edgeless input has a separate value. -/
def coneTransform (r : ℕ) (t : ℝ) : ℝ :=
  if t=1 then 2 else 1+1/sSup {s : ℝ | 0 < s ∧ Nonempty (ScalarConePath r (1/(t-1)) s)}

/-- A height-independent feasible parameter, used to convert a deficit
bound into a bound on the complementary theta increment. -/
def scalarConstantPath {r : ℕ} (hr : 0 < r) {b : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) :
    ScalarConePath r b (b/(1+b)) := by
  let s := b/(1+b)
  let a := Real.sqrt (1-s^2)
  have hd : 0 < 1+b := by linarith
  have hs : 0 ≤ s := div_nonneg hb.le hd.le
  have hs1 : s ≤ 1 := (div_le_one hd).2 (by linarith)
  have hsb : s ≤ b := by
    apply (div_le_iff₀ hd).2
    nlinarith only [sq_nonneg b]
  have has : a^2 = 1-s^2 := Real.sq_sqrt (sub_nonneg.mpr (by simpa using pow_le_pow_left₀ hs hs1 2))
  have hp : s*(1+b)=b := div_mul_cancel₀ _ hd.ne'
  let x (i : ℕ) := if i < r then s else 1
  let y (i : ℕ) := if i < r then a else 0
  refine { x := x, a := y, xpos := ?_, apos := ?_, unit := ?_,
           base := ?_, apex_x := by simp [x], apex_a := by simp [y], step := ?_ }
  · intro i hi
    dsimp [x]; split <;> first | exact hs | norm_num
  · intro i hi
    dsimp [y]; split <;> first | exact Real.sqrt_nonneg _ | norm_num
  · intro i hi
    by_cases h : i < r <;> simp [x,y,h,has] <;> ring
  · change x 0 ^ 2 - b*y 0^2 = -s
    simp only [x,y,if_pos hr,has]
    have hh := congrArg (fun z : ℝ => s*z) hp
    nlinarith only [hh,hp]
  · intro i hi
    by_cases hn : i+1 < r
    · simp only [x,y,if_pos hi,if_pos hn]
      change s ≤ s*s + b*a*a
      nlinarith only [hsb, congrArg (fun z : ℝ => b*z) has, mul_nonneg (sub_nonneg.mpr hb1) (sq_nonneg s)]
    · simp [x,y,hi,hn,s]

private abbrev PathData := ℝ × (ℕ → ℝ) × (ℕ → ℝ)

private def pathEquations (r : ℕ) (b : ℝ) (p : PathData) : Prop :=
  (∀ i, i ≤ r → p.2.1 i^2+p.2.2 i^2=1) ∧
  p.2.1 0^2-b*p.2.2 0^2 = -p.1 ∧
  p.2.1 r = 1 ∧ p.2.2 r = 0 ∧
  ∀ i, i < r → p.1 ≤ p.2.1 i*p.2.1 (i+1)+b*p.2.2 i*p.2.2 (i+1)

private def coordBox : Set (ℕ → ℝ) := Set.pi univ (fun _ => Icc (0:ℝ) 1)
private def pathBox : Set PathData := (Icc (0:ℝ) 1) ×ˢ (coordBox ×ˢ coordBox)
private def pathSet (r : ℕ) (b : ℝ) : Set PathData := pathBox ∩ {p | pathEquations r b p}

private theorem pathCompact (r : ℕ) (b : ℝ) : IsCompact (pathSet r b) := by
  have hc : IsCompact coordBox := isCompact_univ_pi fun _ => isCompact_Icc
  have hb : IsCompact pathBox := isCompact_Icc.prod (hc.prod hc)
  apply hb.inter_right
  simp only [pathEquations,Set.setOf_and,Set.setOf_forall]
  refine IsClosed.inter (isClosed_iInter fun i => isClosed_iInter fun hi => isClosed_eq ?_ ?_)
    (IsClosed.inter (isClosed_eq ?_ ?_) (IsClosed.inter (isClosed_eq ?_ ?_)
      (IsClosed.inter (isClosed_eq ?_ ?_) (isClosed_iInter fun i => isClosed_iInter fun hi =>
        isClosed_le ?_ ?_)))) <;> fun_prop

/-- For a nonnegative slope, all coordinates of a path may be extended
past the apex by the constant apex coordinates without affecting feasibility. -/
private theorem path_to_box {r : ℕ} {b s : ℝ} (hb : 0 ≤ b) (hb1 : b ≤ 1)
    (hs : 0 ≤ s) (p : ScalarConePath r b s) :
    ∃ z ∈ pathSet r b, z.1=s := by
  let x (i : ℕ) := p.x (min i r)
  let a (i : ℕ) := p.a (min i r)
  have hbase := p.base
  have hu0 := p.unit 0 (Nat.zero_le _)
  have hs1 : s ≤ 1 := by
    have h := congrArg (fun z : ℝ => b*z) hu0
    nlinarith only [h,hbase,hb1,sq_nonneg (p.x 0),mul_nonneg hb (sq_nonneg (p.x 0))]
  refine ⟨(s,x,a),⟨⟨⟨hs,hs1⟩,?_,?_⟩,?_⟩,rfl⟩
  · intro i _
    refine ⟨p.xpos _ (min_le_right ..), ?_⟩
    change p.x (min i r) ≤ 1
    nlinarith only [p.unit _ (min_le_right i r),sq_nonneg (p.a (min i r)),sq_nonneg (p.x (min i r)-1)]
  · intro i _
    refine ⟨p.apos _ (min_le_right ..), ?_⟩
    change p.a (min i r) ≤ 1
    nlinarith only [p.unit _ (min_le_right i r),sq_nonneg (p.x (min i r)),sq_nonneg (p.a (min i r)-1)]
  · change (∀ i, i ≤ r → x i^2+a i^2=1) ∧ x 0^2-b*a 0^2 = -s ∧
      x r=1 ∧ a r=0 ∧ ∀ i, i < r → s ≤ x i*x (i+1)+b*a i*a (i+1)
    refine ⟨fun i hi => by simpa [x,a,min_eq_left hi] using p.unit i hi,
      by simpa [x,a] using p.base,by simpa [x] using p.apex_x,by simpa [a] using p.apex_a,?_⟩
    intro i hi
    simpa only [x,a,min_eq_left hi.le,min_eq_left (show i+1 ≤ r from hi)] using p.step i hi

/-- A positive maximum exists for every real base parameter in (0,1],
including values that are not known to be attained by a finite graph. -/
theorem real_scalar_optimum {r : ℕ} (hr : 0 < r) {b : ℝ} (hb : 0 < b) (h1 : b ≤ 1) :
    IsGreatest {s : ℝ | 0<s ∧ Nonempty (ScalarConePath r b s)}
      (sSup {s : ℝ | 0<s ∧ Nonempty (ScalarConePath r b s)}) := by
  have hpos : 0 < b/(1+b) := by positivity
  obtain ⟨z,hz,ze⟩ := path_to_box hb.le h1 hpos.le (scalarConstantPath hr hb h1)
  obtain ⟨m,hm,hmax⟩ := (pathCompact r b).exists_isMaxOn ⟨z,hz⟩ continuous_fst.continuousOn
  have hmp : 0 < m.1 := hpos.trans_le (ze ▸ hmax hz)
  have mx i : 0 ≤ m.2.1 i := (hm.1.2.1 i (mem_univ i)).1
  have ma i : 0 ≤ m.2.2 i := (hm.1.2.2 i (mem_univ i)).1
  have path : ScalarConePath r b m.1 :=
    ⟨m.2.1,m.2.2,fun i _ => mx i,fun i _ => ma i,hm.2.1,hm.2.2.1,
      hm.2.2.2.1,hm.2.2.2.2.1,hm.2.2.2.2.2⟩
  have hg : IsGreatest {s : ℝ | 0<s ∧ Nonempty (ScalarConePath r b s)} m.1 := by
    refine ⟨⟨hmp,⟨path⟩⟩,?_⟩
    rintro s ⟨hs,⟨p⟩⟩
    obtain ⟨w,hw,e⟩ := path_to_box hb.le h1 hs.le p
    exact e ▸ hmax hw
  exact hg.csSup_eq.symm ▸ hg

end MycielskiTheta
