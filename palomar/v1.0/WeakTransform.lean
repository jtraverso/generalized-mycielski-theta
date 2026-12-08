module

public import ScalarDomain
import all ScalarDomain
public import SDPOptimum
import all SDPOptimum
public import WeakLift
import all WeakLift
public import WeakDualKernel
import all WeakDualKernel

@[expose] public section

noncomputable section
namespace MycielskiTheta

theorem theta_eq_coneTransform {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) {r : ℕ} (hr : 0 < r) :
    LovaszTheta.theta (generalizedGraph r G)ᶜ = coneTransform r (LovaszTheta.theta Gᶜ) := by
  by_cases h : 1 < LovaszTheta.theta Gᶜ
  · have hm := cone_scalar_optimum G hr h
    rw [coneTransform,if_neg (ne_of_gt h),hm.csSup_eq]
    simp only [one_div,inv_inv]; ring
  · have hn : ∀ i j, ¬ G.Adj i j := by
      intro i j e
      have := two_le_theta_compl_of_edge G e
      linarith
    rw [theta_compl_of_no_edges G hn,theta_compl_cone_of_no_edges G hn hr]
    simp [coneTransform]

theorem weak_cone_scalar_optimum {V : Type*} [Fintype V] (G : SimpleGraph V)
    {a b : V} (edge : G.Adj a b) {r : ℕ} (hr : 0 < r) :
    IsGreatest {s : ℝ | 0 < s ∧ Nonempty (ScalarConePath r (weakSlope G) s)}
      (weakSlope (generalizedGraph r G)) := by
  classical
  letI : Nonempty V := ⟨a⟩
  let H := generalizedGraph r G
  obtain ⟨i,j,e⟩ := cone_has_edge G hr
  have base := weakSlope_greatest G edge
  obtain ⟨U,hU⟩ := base.1
  have hb := weakSlope_pos G edge
  have hb1 := weakGram_slope_le_one edge hU
  have opt := weakSlope_greatest H e
  have hs := weakSlope_pos H e
  obtain ⟨Y,hY⟩ := opt.1
  obtain ⟨d,hd⟩ := exists_coords_of_posSemidef Y hY.1
  obtain ⟨w⟩ := exists_weak_kernel G edge
  constructor
  · refine ⟨hs,⟨w.toScalar hr hb.le hb1 hs.le d (fun u => (hd u u).trans (hY.2.1 u)) ?_⟩⟩
    intro u v huv
    rw [hd]
    exact hY.2.2 _ _ huv
  · rintro s ⟨_,⟨p⟩⟩
    exact opt.2 (p.liftWeak G U hU)

/-- Weak and strict vector colorings obey the identical real transform,
also for graphs on which the two base invariants differ. -/
theorem vectorChromatic_eq_coneTransform {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) {r : ℕ} (hr : 0 < r) :
    vectorChromatic (generalizedGraph r G) = coneTransform r (vectorChromatic G) := by
  classical
  obtain ⟨u,v,ce⟩ := cone_has_edge G hr
  rw [vectorChromatic_of_edge _ ce]
  by_cases e : ∃ i j, G.Adj i j
  · obtain ⟨i,j,e⟩ := e
    have hb := weakSlope_pos G e
    have h1 : 1+1/weakSlope G ≠ 1 := ne_of_gt (lt_add_of_pos_right _ (div_pos one_pos hb))
    have eqb : 1/(1+1/weakSlope G-1)=weakSlope G := by simp only [add_sub_cancel_left,one_div,inv_inv]
    have hm := weak_cone_scalar_optimum G e hr
    rw [vectorChromatic_of_edge _ e,coneTransform,if_neg h1,eqb,hm.csSup_eq]
  · have hn : ∀ i j, ¬ G.Adj i j := fun i j hi => e ⟨i,j,hi⟩
    have t := theta_compl_cone_of_no_edges G hn hr
    obtain ⟨U,hU,diag,ed⟩ := gram_at_threshold (generalizedGraph r G) 1 (by norm_num) (by rw [t]; norm_num)
    have hweak : WeakGram (generalizedGraph r G) 1 U :=
      ⟨hU,diag,fun i j h => by simpa using (ed i j h).le⟩
    have opt := weakSlope_greatest _ ce
    obtain ⟨Y,hY⟩ := opt.1
    have hval := le_antisymm (weakGram_slope_le_one ce hY) (opt.2 ⟨U,hweak⟩)
    rw [hval]
    simp [vectorChromatic,e,coneTransform] <;> norm_num

end MycielskiTheta
