module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic

@[expose] public section

noncomputable section
namespace MycielskiTheta

/-- Closed-form furthest feasible amplitude of the next layer. -/
def furthestAmplitude (b s x : ℝ) : ℝ :=
  let D := x^2+b^2*(1-x^2)
  if s ≤ x then 1 else (s*x+b*Real.sqrt (1-x^2)*Real.sqrt (D-s^2))/D

/-- Formula (2) of the paper realizes the largest permitted next amplitude,
including at the boundary s=b and when the apex amplitude can be reached. -/
theorem furthestAmplitude_greatest {b s x : ℝ} (hb : 0 < b) (hb' : b ≤ 1)
    (hs : 0 ≤ s) (hsb : s ≤ b) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    IsGreatest {y : ℝ | y ∈ Set.Icc 0 1 ∧ s ≤ x*y+b*Real.sqrt (1-x^2)*Real.sqrt (1-y^2)}
      (furthestAmplitude b s x) := by
  by_cases hxs : s ≤ x
  · rw [show furthestAmplitude b s x = 1 by simp [furthestAmplitude,hxs]]
    refine ⟨⟨⟨zero_le_one,le_rfl⟩,?_⟩,fun y h => h.1.2⟩
    simpa using hxs
  have hxs' : x < s := lt_of_not_ge hxs
  let K := b*Real.sqrt (1-x^2)
  let D := x^2+K^2
  let L := Real.sqrt (D-s^2)
  let Y := (s*x+K*L)/D
  let V := (s*K-x*L)/D
  have hxlt : x < 1 := hxs'.trans_le (hsb.trans hb')
  have hx2 : 0 < 1-x^2 := by
    nlinarith only [mul_pos (sub_pos.mpr hxlt) (show 0 < 1+x by linarith [hx.1])]
  have hK : 0 < K := mul_pos hb (Real.sqrt_pos.mpr hx2)
  have hD : 0 < D := add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hK)
  have hK2 : K^2 = b^2*(1-x^2) := by dsimp only [K]; rw [mul_pow,Real.sq_sqrt hx2.le]
  have hD2 : D=x^2+b^2*(1-x^2) := by dsimp only [D]; rw [hK2]
  have Hb2 : b^2 ≤ 1 := by simpa using pow_le_pow_left₀ hb.le hb' 2
  have hs2 : s^2 ≤ D := by
    nlinarith only [hD2,mul_nonneg (sq_nonneg x) (sub_nonneg.mpr Hb2),pow_le_pow_left₀ hs hsb 2]
  have hL : 0 ≤ L := Real.sqrt_nonneg _
  have hL2 : L^2=D-s^2 := Real.sq_sqrt (sub_nonneg.mpr hs2)
  have hY : 0 ≤ Y := div_nonneg (add_nonneg (mul_nonneg hs hx.1) (mul_nonneg hK.le hL)) hD.le
  have hV : 0 ≤ V := by
    apply div_nonneg _ hD.le
    have ht : (s*K)^2-(x*L)^2=(s^2-x^2)*D := by
      rw [mul_pow s K, mul_pow x L, hL2]; dsimp only [D]; ring
    have hpos : 0 < s^2-x^2 := by
      nlinarith only [mul_pos (sub_pos.mpr hxs') (show 0 < s+x by linarith [hx.1])]
    by_contra! hbad
    have hn : s*K < x*L := by linarith
    have hh := pow_le_pow_left₀ (mul_nonneg hs hK.le) hn.le 2
    nlinarith only [hh,ht,mul_pos hpos hD]
  have res : Y^2+V^2=1 := by
    calc
      _ = ((s^2+L^2)*D)/D^2 := by
        dsimp only [Y,V]; rw [div_pow,div_pow,←add_div]; congr 1; dsimp only [D]; ring
      _ = 1 := by rw [hL2]; field_simp [hD.ne'] <;> ring
  have hdot : x*Y+K*V=s := by
    dsimp only [Y,V]; field_simp [hD.ne'] <;> dsimp [D] <;> ring
  have hcross : K*Y-x*V=L := by
    dsimp only [Y,V]; field_simp [hD.ne'] <;> dsimp [D] <;> ring
  have hYle : Y ≤ 1 := by nlinarith only [res,sq_nonneg V,sq_nonneg (Y-1)]
  have altY : Real.sqrt (1-Y^2)=V := by
    rw [show 1-Y^2=V^2 by linarith only [res],Real.sqrt_sq hV]
  have hfun : furthestAmplitude b s x=Y := by simp [furthestAmplitude,hxs,Y,L,hD2,K]
  rw [hfun]
  refine ⟨⟨⟨hY,hYle⟩,?_⟩,?_⟩
  · change s ≤ x*Y+K*Real.sqrt (1-Y^2)
    rw [altY,hdot]
  · rintro y ⟨hy,hlink⟩
    let z := Real.sqrt (1-y^2)
    have hz : z^2=1-y^2 := Real.sq_sqrt (sub_nonneg.mpr
      (by simpa using pow_le_pow_left₀ hy.1 hy.2 2))
    change s ≤ x*y+K*z at hlink
    by_contra! hbad
    have hstrict : Y*y+V*z < 1 := by
      nlinarith only [res,hz,sq_pos_of_pos (sub_pos.mpr hbad),sq_nonneg (V-z)]
    have hyL : L*y=K*(Y*y+V*z)-V*(x*y+K*z) := by rw [←hcross]; ring
    have hYL : L*Y=K-V*s := by
      calc
        _ = K*(Y^2+V^2)-V*(x*Y+K*V) := by rw [←hcross]; ring
        _ = _ := by rw [res,hdot]; ring
    nlinarith only [hyL,hYL,mul_lt_mul_of_pos_left hstrict hK,
      mul_le_mul_of_nonneg_left hlink hV,mul_le_mul_of_nonneg_left hbad.le hL]

end MycielskiTheta
