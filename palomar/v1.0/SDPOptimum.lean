module

public import Universal
import all Universal
public import ScalarBlocks
import all ScalarBlocks

@[expose] public section

noncomputable section

namespace MycielskiTheta

/-- The positive feasible parameters of the two layer matrices have an
attained maximum. Its reciprocal gives the usual complementary theta of
the generalized Mycielski graph, for every positive height. -/
theorem cone_sdp_optimum {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) {r : ℕ} (hr : 0 < r)
    (hbase : 1 < LovaszTheta.theta Gᶜ) :
    IsGreatest {s : ℝ | 0 < s ∧ Nonempty (ConeBlocks r (1/(LovaszTheta.theta Gᶜ-1)) s)}
      (1/(LovaszTheta.theta (generalizedGraph r G)ᶜ-1)) := by
  classical
  let H := generalizedGraph r G
  let k := LovaszTheta.theta Gᶜ-1
  let l := LovaszTheta.theta Hᶜ-1
  have hk : 0 < k := sub_pos.mpr hbase
  have hl : 0 < l := by
    have h := two_le_theta_compl_cone G hr
    dsimp [l,H]; linarith
  have ht : LovaszTheta.theta Gᶜ = k+1 := by dsimp [k]; ring
  have hu : LovaszTheta.theta Hᶜ = l+1 := by dsimp [l]; ring
  change IsGreatest {s : ℝ | 0 < s ∧ Nonempty (ConeBlocks r (1/k) s)} (1/l)
  constructor
  · obtain ⟨p⟩ := exists_theta_kernel G k hk ht
    obtain ⟨d, du, de⟩ := theta_strict_vectors H l hl hu
    exact ⟨by positivity, ⟨p.toBlocks r (1/l) d du de⟩⟩
  · rintro s ⟨hs, ⟨p⟩⟩
    obtain ⟨U,hU,uu,ue⟩ := gram_at_threshold G k hk ht.le
    obtain ⟨c,cu,ce⟩ := p.toConeColor G U hU uu ue
    have hv := theta_le_of_strict_vectors H s hs c cu ce
    have hv' : l ≤ 1/s := by linarith only [hv,hu]
    apply (le_div_iff₀ hl).2
    simpa only [mul_comm] using (le_div_iff₀ hs).1 hv'

/-- The same maximum can be found using only nonnegative scalar amplitudes
along the layers. -/
theorem cone_scalar_optimum {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) {r : ℕ} (hr : 0 < r)
    (hbase : 1 < LovaszTheta.theta Gᶜ) :
    IsGreatest {s : ℝ | 0 < s ∧ Nonempty (ScalarConePath r (1/(LovaszTheta.theta Gᶜ-1)) s)}
      (1/(LovaszTheta.theta (generalizedGraph r G)ᶜ-1)) := by
  have h := cone_sdp_optimum G hr hbase
  have hb : 0 ≤ 1/(LovaszTheta.theta Gᶜ-1) := div_nonneg zero_le_one (sub_nonneg.mpr hbase.le)
  constructor
  · exact ⟨h.1.1, (scalarPath_iff_blocks hr hb h.1.1.le).2 h.1.2⟩
  · rintro s ⟨hs,hp⟩
    exact h.2 ⟨hs, (scalarPath_iff_blocks hr hb hs.le).1 hp⟩

end MycielskiTheta
