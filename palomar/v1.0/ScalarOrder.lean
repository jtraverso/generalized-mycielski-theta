module

public import ScalarDomain
import all ScalarDomain
public import WeakCompression
import all WeakCompression

@[expose] public section

noncomputable section
open Set
namespace MycielskiTheta

/-- A path stays feasible when the base slope is increased: links improve,
and clipping restores equality at the base. -/
def ScalarConePath.raiseBase {b B s : ℝ} {r : ℕ} (p : ScalarConePath r b s)
    (hB : 0 ≤ B) (hB1 : B ≤ 1) (h : b ≤ B) (hs : 0 ≤ s) : ScalarConePath r B s := by
  apply repairScalarBase hB hB1 hs p.x p.a p.xpos p.apos p.unit _ p.apex_x
  · intro i hi
    have m := mul_nonneg (sub_nonneg.mpr h) (mul_nonneg (p.apos i hi.le) (p.apos (i+1) hi))
    nlinarith only [p.step i hi,m]
  · nlinarith only [p.base,mul_nonneg (sub_nonneg.mpr h) (sq_nonneg (p.a 0))]

/-- Monotonicity of the common transform on the whole interval [2,∞). -/
theorem coneTransform_monotoneOn {r : ℕ} (hr : 0 < r) :
    MonotoneOn (coneTransform r) (Ici (2:ℝ)) := by
  intro t ht u hu htu
  change 2 ≤ t at ht
  change 2 ≤ u at hu
  have dt : 0 < t-1 := by linarith
  have du : 0 < u-1 := by linarith
  have bt : 0 < 1/(t-1) := div_pos one_pos dt
  have bu : 0 < 1/(u-1) := div_pos one_pos du
  have bt1 : 1/(t-1) ≤ 1 := (div_le_one dt).2 (by linarith)
  have bu1 : 1/(u-1) ≤ 1 := (div_le_one du).2 (by linarith)
  have hbt : 1/(u-1) ≤ 1/(t-1) := (div_le_div_iff₀ du dt).2 (by linarith)
  have tmax := real_scalar_optimum hr bt bt1
  have umax := real_scalar_optimum hr bu bu1
  obtain ⟨p⟩ := umax.1.2
  have comp := tmax.2 ⟨umax.1.1,⟨p.raiseBase bt.le bt1 hbt umax.1.1.le⟩⟩
  rw [coneTransform,coneTransform,if_neg (by linarith : t ≠ 1),if_neg (by linarith : u ≠ 1)]
  apply add_le_add le_rfl
  exact (div_le_div_iff₀ tmax.1.1 umax.1.1).2 (by simpa only [one_mul] using comp)

end MycielskiTheta
