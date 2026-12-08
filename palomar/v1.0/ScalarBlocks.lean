module

public import ConeBlocks
import all ConeBlocks
public import Mathlib.Tactic

@[expose] public section

noncomputable section

open Matrix
namespace MycielskiTheta

private def number {r : ℕ} : Option (Fin r) → ℕ
  | none => r
  | some i => i.val

private def pdot (v w : ℝ × ℝ) : ℝ := v.1*w.1 + v.2*w.2
private def rot (q : ℝ) (v : ℝ × ℝ) : ℝ × ℝ :=
  (q*v.1 - Real.sqrt (1-q^2)*v.2, Real.sqrt (1-q^2)*v.1 + q*v.2)
private def vecs (q : ℕ → ℝ) : ℕ → ℝ × ℝ
  | 0 => (1,0)
  | n+1 => rot (q n) (vecs q n)

private theorem vecs_unit (q : ℕ → ℝ) (hq : ∀ n, (q n)^2 ≤ 1) :
    ∀ n, pdot (vecs q n) (vecs q n) = 1 := by
  intro n
  induction n with
  | zero => norm_num [pdot,vecs]
  | succ n ih =>
    change pdot (rot (q n) (vecs q n)) (rot (q n) (vecs q n)) = 1
    have hrad := Real.sq_sqrt (sub_nonneg.mpr (hq n))
    calc
      _ = ((q n)^2 + Real.sqrt (1-(q n)^2)^2)*pdot (vecs q n) (vecs q n) := by dsimp [rot,pdot]; ring
      _ = 1 := by rw [hrad,ih]; ring

private theorem vecs_link (q : ℕ → ℝ) (hq : ∀ n, (q n)^2 ≤ 1) (i : ℕ) :
    pdot (vecs q i) (vecs q (i+1)) = q i := by
  calc
    _ = (q i)*pdot (vecs q i) (vecs q i) := by change pdot _ (rot _ _) = _; dsimp [pdot,rot]; ring
    _ = _ := by rw [vecs_unit q hq,mul_one]

private def scale (x : ℝ) (v : ℝ × ℝ) := (x*v.1,x*v.2)
private def gram {I : Type*} (v : I → ℝ × ℝ) : Matrix I I ℝ :=
  Matrix.vecMulVec (fun i => (v i).1) (fun i => (v i).1) +
  Matrix.vecMulVec (fun i => (v i).2) (fun i => (v i).2)

private theorem gram_psd {I : Type*} (v : I → ℝ × ℝ) : (gram v).PosSemidef := by
  have h (f : I → ℝ) : (Matrix.vecMulVec f f).PosSemidef := by
    simpa using Matrix.posSemidef_vecMulVec_self_star f
  exact (h _).add (h _)

private theorem gram_apply {I : Type*} (v : I → ℝ × ℝ) (z : I → ℝ) (i j : I) :
    gram (fun k => scale (z k) (v k)) i j = z i*z j*pdot (v i) (v j) := by
  simp [gram, pdot, scale, Matrix.vecMulVec] <;> ring

/-- Realize a scalar path by two Gram matrices each built in the plane. -/
def ScalarConePath.toBlocks {r : ℕ} {b s : ℝ} (hs : 0 ≤ s) (p : ScalarConePath r b s) :
    ConeBlocks r b s := by
  let f (i : ℕ) := p.x i * p.x (i+1) + b*p.a i*p.a (i+1)
  let q (i : ℕ) := if i < r then s/f i else 0
  have hlim (i : ℕ) : 0 ≤ q i ∧ q i ≤ 1 := by
    by_cases h : i < r
    · have hi : s ≤ f i := p.step i h
      have hf : 0 ≤ f i := hs.trans hi
      rw [show q i = s / f i by simp [q,h]]
      refine ⟨div_nonneg hs hf, ?_⟩
      rcases eq_or_lt_of_le hf with he | he
      · simp [← he]
      · exact (div_le_one he).2 hi
    · simp [q,h]
  have hq (i : ℕ) : q i ^ 2 ≤ 1 := by
    simpa using pow_le_pow_left₀ (hlim i).1 (hlim i).2 2
  have hq' (i : ℕ) : (-q i)^2 ≤ 1 := by simpa using hq i
  have hfq (i : ℕ) (h : i < r) : f i * q i = s := by
    have hqv : q i = s / f i := by simp [q,h]
    rw [hqv]
    by_cases hz : f i = 0
    · have hbound : s ≤ f i := p.step i h
      have h0 : s = 0 := le_antisymm (hbound.trans_eq hz) hs
      simp [h0]
    · field_simp
  let va (i : Option (Fin r)) := vecs (fun n => -q n) (number i)
  let vb (i : Option (Fin r)) := vecs q (number i)
  let xa (i : Option (Fin r)) := p.x (number i)
  let xb (i : Option (Fin r)) := p.a (number i)
  let A := gram (fun i => scale (xa i) (va i))
  let B := gram (fun i => scale (xb i) (vb i))
  have hA i j : A i j = xa i * xa j * pdot (va i) (va j) := gram_apply _ _ _ _
  have hB i j : B i j = xb i * xb j * pdot (vb i) (vb j) := gram_apply _ _ _ _
  have huA (i) : pdot (va i) (va i) = 1 := vecs_unit _ hq' _
  have huB (i) : pdot (vb i) (vb i) = 1 := vecs_unit _ hq _
  have hsucc (i j : Option (Fin r)) (hi : number i < r) (he : number i + 1 = number j) :
      A i j - b*B i j = -s := by
    have ai : pdot (va i) (va j) = -q (number i) := by
      dsimp [va]; rw [← he]; exact vecs_link _ hq' _
    have bi : pdot (vb i) (vb j) = q (number i) := by
      dsimp [vb]; rw [← he]; exact vecs_link _ hq _
    rw [hA,hB,ai,bi]
    have hh := hfq (number i) hi
    dsimp only [xa,xb]
    dsimp only [f] at hh
    rw [he] at hh
    nlinarith only [hh]
  have hbNone (i) : B i none = 0 := by rw [hB]; simp [xb,number,p.apex_a]
  refine { A := A, B := B, psdA := gram_psd _, psdB := gram_psd _, unit := ?_,
           apex_zero := hbNone, link := ?_, apex := ?_ }
  · intro i
    have hi : number i ≤ r := by cases i with | none => exact le_rfl | some j => exact j.isLt.le
    rw [hA,hB,huA,huB,mul_one,mul_one]
    simpa only [pow_two] using p.unit (number i) hi
  · intro i j hl
    rcases hl with ⟨hi,hj⟩ | h | h
    · rw [hA,hB]
      have e : i = j := Fin.ext (hi.trans hj.symm)
      subst j
      rw [huA,huB,mul_one,mul_one]
      simpa [xa,xb,number,hi,pow_two] using p.base
    · exact hsucc _ _ i.isLt h
    · have eqn := hsucc (some j) (some i) j.isLt h
      have syA : A (some j) (some i) = A (some i) (some j) := by simpa using (gram_psd _ : A.PosSemidef).isHermitian.apply (some i) (some j)
      have syB : B (some j) (some i) = B (some i) (some j) := by simpa using (gram_psd _ : B.PosSemidef).isHermitian.apply (some i) (some j)
      rwa [syA,syB] at eqn
  · intro i hi
    simpa [hbNone] using hsucc (some i) none i.isLt hi

/-- Scalar feasibility is equivalent to the two-block SDP at every positive height. -/
theorem scalarPath_iff_blocks {r : ℕ} (hr : 0 < r) {b s : ℝ} (hb : 0 ≤ b) (hs : 0 ≤ s) :
    Nonempty (ScalarConePath r b s) ↔ Nonempty (ConeBlocks r b s) :=
  ⟨fun ⟨p⟩ => ⟨p.toBlocks hs⟩, fun ⟨p⟩ => ⟨p.toScalar hr hb⟩⟩

end MycielskiTheta
