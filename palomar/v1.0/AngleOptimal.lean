module

public import AngleSaturation
import all AngleSaturation

@[expose] public section

noncomputable section
namespace MycielskiTheta

private theorem path_mem {r : ℕ} {b s : ℝ} (p : ScalarConePath r b s) (i : ℕ) (hi : i≤r) :
    p.x i ∈ Set.Icc (0:ℝ) 1 :=
  ⟨p.xpos i hi,by nlinarith only [p.unit i hi,sq_nonneg (p.a i),sq_nonneg (p.x i-1)]⟩

private theorem path_sqrt {r : ℕ} {b s : ℝ} (p : ScalarConePath r b s) (i : ℕ) (hi : i≤r) :
    Real.sqrt (1-p.x i^2)=p.a i := by
  rw [show 1-p.x i^2=p.a i^2 by linarith only [p.unit i hi],Real.sqrt_sq (p.apos i hi)]

/-- A saturated increasing path has the greatest feasible parameter. -/
theorem SaturatedPath.bounds {n : ℕ} {b s σ : ℝ} (p : SaturatedPath (n+1) b s)
    (q : ScalarConePath (n+1) b σ) (hb : 0 ≤ b) (hb' : b ≤ 1) (hs : s < b) : σ ≤ s := by
  by_contra! hbad
  have base : q.x 0 ≤ p.x 0 := by
    by_contra! hx
    have hdiff : 0 < q.x 0^2-p.x 0^2 := by
      nlinarith only [mul_pos (sub_pos.mpr hx) (show 0 < q.x 0+p.x 0 by linarith [p.xpos 0 (Nat.zero_le _)])]
    nlinarith only [q.base,p.base,hbad,congrArg (fun t : ℝ => b*t) (q.unit 0 (Nat.zero_le _)),
      congrArg (fun t : ℝ => b*t) (p.unit 0 (Nat.zero_le _)),mul_nonneg hb hdiff.le,hdiff]
  have hle : ∀ i, i≤n → q.x i ≤ p.x i := by
    intro i; induction i with
    | zero => exact fun _ => base
    | succ i ih =>
      intro hi
      have hi' : i < n+1 := by omega
      have hsucc : i+1 ≤ n+1 := hi'
      apply compare_circle_step hb hb' hs (path_mem q i hi'.le) (path_mem q (i+1) hsucc)
        (path_mem p.toScalarConePath i hi'.le) (path_mem p.toScalarConePath (i+1) hsucc)
        (ih (by omega)) (p.increasing i hi')
      · rw [path_sqrt q i hi'.le,path_sqrt q (i+1) hsucc]
        exact hbad.trans_le (q.step i hi')
      · rw [path_sqrt p.toScalarConePath i hi'.le,path_sqrt p.toScalarConePath (i+1) hsucc]
        exact p.tight i hi'
  have ht := p.tight n (Nat.lt_succ_self _)
  have hu := q.step n (Nat.lt_succ_self _)
  rw [p.apex_x,p.apex_a] at ht
  rw [q.apex_x,q.apex_a] at hu
  linarith only [ht,hu,hle n le_rfl,hbad]

/-- Turn each active link into a strict edge product using one alternating
coordinate. The scale factors of the original vectors stay nonnegative. -/
def SaturatedPath.signed {r : ℕ} {b s : ℝ} (p : SaturatedPath r b s) : SignedAmplitudes r b s := by
  let sign (i : ℕ) := (-1:ℝ)^i
  have square (i : ℕ) : sign i*sign i=1 := by simp [sign,←mul_pow]
  have next (i : ℕ) : sign i*sign (i+1) = -1 := by
    calc
      _ = -(sign i*sign i) := by simp [sign,pow_succ]
      _ = -1 := by rw [square]
  let x (i : Fin r) := sign i.val*p.x i.val
  have adjacent (i j : Fin r) (h : i.val+1=j.val) :
      x i*x j + (p.a i.val*p.a j.val)*(-b) = -s := by
    have hh := p.tight i.val i.isLt
    rw [h] at hh
    calc
      _ = (sign i.val*sign j.val)*(p.x i.val*p.x j.val) + (p.a i.val*p.a j.val)*(-b) := by dsimp [x]; ring
      _ = -s := by
        have hsg : sign i.val*sign j.val = -1 := by rw [←h,next]
        rw [hsg]; linarith only [hh]
  refine {
    first := x
    scale := fun i => p.a i.val
    apex := sign r
    scale_nonneg := fun i => p.apos i.val i.isLt.le
    layer_unit := ?_
    apex_unit := square _
    edge_eq := ?_
    apex_eq := ?_ }
  · intro i
    calc
      _ = (sign i.val*sign i.val)*p.x i.val^2 + p.a i.val^2 := by dsimp [x]; ring
      _ = _ := by rw [square,one_mul]; exact p.unit _ i.isLt.le
  · intro i j h
    rcases h with ⟨hi,hj⟩ | he | he
    · change (sign i.val*p.x i.val)*(sign j.val*p.x j.val)+(p.a i.val*p.a j.val)*(-b) = -s
      simp only [hi,hj,sign,pow_zero,one_mul]
      nlinarith only [p.base]
    · exact adjacent _ _ he
    · convert adjacent j i he using 1 <;> ring
  · intro i hi
    have hh := p.tight i.val i.isLt
    rw [hi,p.apex_x,p.apex_a] at hh
    calc
      _ = (sign i.val*sign r)*p.x i.val := by dsimp [x]; ring
      _ = -s := by
        have hhsg := next i.val
        rw [hi] at hhsg
        rw [hhsg]
        linarith only [hh]

/-- Saturation occurs at the actual real supremum for every base parameter,
including those whose complementary theta value has no specified graph. -/
theorem exists_optimal_saturated {r : ℕ} (hr : 0 < r) {b : ℝ} (hb : 0 < b) (hb' : b ≤ 1) :
    Nonempty (SaturatedPath r b (sSup {s : ℝ | 0 < s ∧ Nonempty (ScalarConePath r b s)})) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hr)
  obtain ⟨s,hs,hsb,⟨p⟩⟩ := exists_saturated_path hb hb' n
  have hm : IsGreatest {z : ℝ | 0 < z ∧ Nonempty (ScalarConePath (n+1) b z)} s := by
    refine ⟨⟨hs,⟨p.toScalarConePath⟩⟩,?_⟩
    rintro z ⟨_,⟨q⟩⟩
    exact p.bounds q hb.le hb' hsb
  rw [hm.csSup_eq]
  exact ⟨p⟩

/-- The graph's ordinary optimal cone parameter admits a lift preserving
all edge inner products in just one extra coordinate. -/
theorem exists_optimal_signed {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    (ht : 1 < LovaszTheta.theta Gᶜ) {r : ℕ} (hr : 0 < r) :
    Nonempty (SignedAmplitudes r (1/(LovaszTheta.theta Gᶜ-1))
      (1/(LovaszTheta.theta (generalizedGraph r G)ᶜ-1))) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hr)
  let b := 1/(LovaszTheta.theta Gᶜ-1)
  have hpos := sub_pos.mpr ht
  have hb : 0 < b := div_pos zero_lt_one hpos
  have hedge : ∃ i j, G.Adj i j := by
    by_contra! hnone
    linarith only [theta_compl_of_no_edges G hnone,ht]
  obtain ⟨i,j,he⟩ := hedge
  have hb' : b ≤ 1 := (div_le_one hpos).2 (by linarith only [two_le_theta_compl_of_edge G he])
  obtain ⟨s,hs,hsb,⟨p⟩⟩ := exists_saturated_path hb hb' n
  have h := cone_scalar_optimum G hr ht
  obtain ⟨q⟩ := h.1.2
  have eqn := le_antisymm (p.bounds q hb.le hb' hsb) (h.2 ⟨hs,⟨p.toScalarConePath⟩⟩)
  rw [eqn]
  exact ⟨p.signed⟩

/-- Explicit graph-level dimension bound. Given optimal base vectors indexed
by D, the new optimal cone vectors are indexed by Option D, whose cardinality
is one larger. -/
theorem optimal_color_add_coordinate {V D : Type*} [Fintype V] [Nonempty V] [Fintype D]
    (G : SimpleGraph V) (ht : 1 < LovaszTheta.theta Gᶜ) {r : ℕ} (hr : 0 < r)
    (c : V → D → ℝ) (hu : ∀ i, coordDot (c i) (c i) = 1)
    (he : ∀ i j, G.Adj i j → coordDot (c i) (c j) = -(1/(LovaszTheta.theta Gᶜ-1))) :
    ∃ y : ConeVertex r V → Option D → ℝ, (∀ i, coordDot (y i) (y i)=1) ∧
      ∀ i j, (generalizedGraph r G).Adj i j → coordDot (y i) (y j) =
        -(1/(LovaszTheta.theta (generalizedGraph r G)ᶜ-1)) := by
  obtain ⟨p⟩ := exists_optimal_signed G ht hr
  exact ⟨p.extend c,p.unit_lift c hu,fun _ _ e => p.strict_edge_lift c he e⟩

/-- With saturated amplitudes each positive block is an explicit outer
product, so one real coordinate per block suffices. -/
theorem SignedAmplitudes.rank_one_blocks {r : ℕ} {b s : ℝ} (p : SignedAmplitudes r b s) :
    ∃ (q : ConeBlocks r b s) (v w : Option (Fin r) → ℝ),
      q.A = Matrix.vecMulVec v v ∧ q.B = Matrix.vecMulVec w w := by
  let v (i : Option (Fin r)) := i.elim p.apex p.first
  let w (i : Option (Fin r)) := i.elim 0 p.scale
  have psd (f : Option (Fin r) → ℝ) : (Matrix.vecMulVec f f).PosSemidef := by
    simpa using Matrix.posSemidef_vecMulVec_self_star f
  let q : ConeBlocks r b s :=
    { A := Matrix.vecMulVec v v, B := Matrix.vecMulVec w w, psdA := psd _, psdB := psd _,
      unit := by
        rintro (_ | i)
        · simpa [Matrix.vecMulVec,v,w] using p.apex_unit
        · exact p.layer_unit i
      apex_zero := by intro i; simp [Matrix.vecMulVec,w]
      link := by
        intro i j h
        change p.first i*p.first j-b*(p.scale i*p.scale j) = -s
        nlinarith only [p.edge_eq i j h]
      apex := fun i hi => p.apex_eq i hi }
  exact ⟨q,v,w,rfl,rfl⟩

end MycielskiTheta
