module

public import Coloring
import all Coloring
public import Optimality
import all Optimality
public import Coordinates
import all Coordinates
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum

@[expose] public section

noncomputable section

namespace MycielskiTheta

/-- The unique admissible root supplies the ordered saturated path that is
used both for the upper bound and for optimal colorings. -/
noncomputable def threeLayerSaturated {k h : ℝ} (hk : 1 ≤ k) (hh : 0 < h)
    (hadm : 2*k*h+h^2 < 1)
    (hrad : GeneralizedMycielski.ThreeLayerPolynomial.radicalEquation k h) :
    SaturatedThree (1/k) (1/(k+h)) := Classical.choice (show Nonempty _ from by
  obtain ⟨x,y,z,w,v,hx,hy,hz,hw,hv,hu₀,hu₁,hu₂,hb,hl₀,hl₁,ho₀,ho₁⟩ :=
    three_layer_coordinates hk hh hadm hrad
  exact ⟨{ x₀ := x, x₁ := y, a₀ := z, a₁ := w, a₂ := v,
           nonneg_x₀ := hx, nonneg_x₁ := hy, nonneg_a₀ := hz,
           nonneg_a₁ := hw, nonneg_a₂ := hv, unit₀ := hu₀,
           unit₁ := hu₁, unit₂ := hu₂, base := hb, step₀ := hl₀,
           step₁ := hl₁, order₀ := ho₀, order₁ := ho₁ }⟩)

/-- Use alternating signs in the added coordinate on the three layers. -/
def SaturatedThree.signedAmplitudes {b s : ℝ} (p : SaturatedThree b s) :
    SignedAmplitudes 3 b s where
  first := ![p.x₀, -p.x₁, s]
  scale := ![p.a₀, p.a₁, p.a₂]
  apex := -1
  scale_nonneg := by
    intro i
    fin_cases i <;> first | exact p.nonneg_a₀ | exact p.nonneg_a₁ | exact p.nonneg_a₂
  layer_unit := by
    intro i
    fin_cases i <;> norm_num <;> nlinarith only [p.unit₀,p.unit₁,p.unit₂]
  apex_unit := by norm_num
  edge_eq := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> norm_num [LayerLink] at hij <;> norm_num <;>
      nlinarith only [p.base,p.step₀,p.step₁]
  apex_eq := by
    intro i hi
    fin_cases i <;> norm_num at hi <;> norm_num

end MycielskiTheta
