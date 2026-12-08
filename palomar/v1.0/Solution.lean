module

public import Universal
import all Universal

@[expose] public section

namespace MycielskiRegistry
open scoped BigOperators
open MycielskiTheta

/-- The real trace-one primal semidefinite program, with zeros on edges. -/
noncomputable def thetaValue {V : Type*} [Fintype V] (G : SimpleGraph V) : ℝ :=
  sSup ((fun X : Matrix V V ℝ => ∑ i, ∑ j, X i j) ''
    {X : Matrix V V ℝ | X.PosSemidef ∧ X.trace = 1 ∧ ∀ i j, G.Adj i j → X i j = 0})

variable {V W : Type*} [Fintype V] [Fintype W] [Nonempty V] [Nonempty W]

theorem cone_theta_mono (G : SimpleGraph V) (H : SimpleGraph W)
    {r : ℕ} (hr : 0 < r) (hle : thetaValue Gᶜ ≤ thetaValue Hᶜ) :
    thetaValue (generalizedGraph r G)ᶜ ≤ thetaValue (generalizedGraph r H)ᶜ :=
  MycielskiTheta.cone_theta_mono G H hr hle

theorem cone_theta_congr (G : SimpleGraph V) (H : SimpleGraph W)
    {r : ℕ} (hr : 0 < r) (heq : thetaValue Gᶜ = thetaValue Hᶜ) :
    thetaValue (generalizedGraph r G)ᶜ = thetaValue (generalizedGraph r H)ᶜ :=
  MycielskiTheta.cone_theta_congr G H hr heq

end MycielskiRegistry
