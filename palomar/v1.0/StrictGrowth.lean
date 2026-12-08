module

public import ConeBlocks
import all ConeBlocks
public import Duality
import all Duality
public import EdgeBound
import all EdgeBound

@[expose] public section

noncomputable section

open Matrix
namespace MycielskiTheta

/-- At the boundary parameter every layer of the first PSD block would
vanish. Its last layer must still have nonzero product with the apex. -/
theorem ConeBlocks.target_lt_base {r : ℕ} (hr : 0 < r) {b s : ℝ} (hb : 0 < b)
    (p : ConeBlocks r b s) : s < b := by
  cases r with
  | zero => omega
  | succ n =>
    by_contra! hbs
    have zero_row {i : Option (Fin (n+1))} (hi : p.A i i = 0) (j) :
        p.A i j = 0 := by
      have h := block_entry_bounds p.psdA i j
      simp only [hi, Real.sqrt_zero, zero_mul, neg_zero] at h
      exact le_antisymm h.2 h.1
    have hz : ∀ i : Fin (n+1), p.A (some i) (some i) = 0 := by
      intro i
      induction i using Fin.induction with
      | zero =>
        have hbase := p.link 0 0 (Or.inl ⟨rfl,rfl⟩)
        have hunit := congrArg (fun t : ℝ => b*t) (p.unit (some 0))
        have hd : 0 ≤ p.A (some 0) (some 0) := p.psdA.diag_nonneg
        nlinarith only [hd, mul_nonneg hb.le hd, hbase, hunit, hbs]
      | succ j hj =>
        let i := some j.castSucc
        let k := some j.succ
        have hi : p.A i i = 0 := hj
        have hbii : p.B i i = 1 := by linarith only [p.unit i, hi]
        have hlink : p.A i k - b * p.B i k = -s :=
          p.link j.castSucc j.succ (Or.inr (Or.inl rfl))
        rw [zero_row hi k] at hlink
        have hbij : 1 ≤ p.B i k := by
          by_contra! hlt
          nlinarith only [hlink,hbs,mul_pos hb (sub_pos.mpr hlt)]
        have hu := (block_entry_bounds p.psdB i k).2
        rw [hbii, Real.sqrt_one, one_mul] at hu
        have hsq := pow_le_pow_left₀ (show (0:ℝ) ≤ 1 by norm_num) (hbij.trans hu) 2
        rw [Real.sq_sqrt (p.psdB.diag_nonneg (i := k))] at hsq
        have ha : 0 ≤ p.A k k := p.psdA.diag_nonneg
        change p.A k k = 0
        nlinarith only [ha, p.unit k, hsq]
    have hl := p.apex (Fin.last n) rfl
    rw [zero_row (hz (Fin.last n)) none] at hl
    linarith

/-- Positive-height cones strictly increase complementary Lovász theta for
every finite nonempty graph, including edgeless input. -/
theorem theta_compl_lt_cone {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) {r : ℕ} (hr : 0 < r) :
    LovaszTheta.theta Gᶜ < LovaszTheta.theta (generalizedGraph r G)ᶜ := by
  classical
  have hcone := two_le_theta_compl_cone G hr
  by_cases hn : LovaszTheta.theta Gᶜ ≤ 1
  · linarith
  let k := LovaszTheta.theta Gᶜ - 1
  let H := generalizedGraph r G
  let K := LovaszTheta.theta Hᶜ - 1
  have hk : 0 < k := by dsimp [k]; linarith
  have hK : 0 < K := by dsimp [K,H]; linarith
  obtain ⟨p⟩ := exists_theta_kernel G k hk (by dsimp [k]; ring)
  obtain ⟨c,hu,he⟩ := theta_strict_vectors H K hK (by dsimp [K]; ring)
  have hless := (p.toBlocks r (1/K) c hu he).target_lt_base hr (by positivity)
  have hlt := (div_lt_div_iff₀ hK hk).1 hless
  change LovaszTheta.theta Gᶜ < LovaszTheta.theta Hᶜ
  change (1 : ℝ) * k < 1*K at hlt
  dsimp [k,K] at hlt
  linarith

end MycielskiTheta
