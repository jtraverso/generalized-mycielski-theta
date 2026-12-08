module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Combinatorics.SimpleGraph.Basic

@[expose] public section

open scoped BigOperators

namespace MycielskiTheta

/-- The two positive kernels that act on the original vertex coordinates.
The vanishing row sums identify the apex and the normalization sets the
edge inner product after compression. -/
structure GraphPair {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (b : ℝ) where
  P : Matrix V V ℝ
  Q : Matrix V V ℝ
  mass : V → ℝ
  psdP : P.PosSemidef
  psdQ : Q.PosSemidef
  diag_sum : ∀ u v, P u v + Q u v = if u = v then mass u else 0
  total : ∑ u, mass u = 1
  support : ∀ u v, ¬ G.Adj u v → P u v - b * Q u v = 0
  normalized : (∑ u, ∑ v, (P u v - b * Q u v)) = 1
  qrow : ∀ u, ∑ v, Q u v = 0

end MycielskiTheta
