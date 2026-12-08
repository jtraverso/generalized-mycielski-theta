module

public import WeakParameter
import all WeakParameter

@[expose] public section

noncomputable section
open Matrix
open scoped BigOperators Matrix
namespace MycielskiTheta

variable {V D : Type*} [Fintype V] [Fintype D]

theorem weakGram_of_vectors (G : SimpleGraph V) (s : ℝ) (c : V → D → ℝ)
    (hu : ∀ u, coordDot (c u) (c u)=1)
    (he : ∀ u v, G.Adj u v → coordDot (c u) (c v) ≤ -s) : ∃ U, WeakGram G s U := by
  let M : Matrix D V ℝ := fun d i => c i d
  have entry (i j : V) : (Mᴴ*M) i j = coordDot (c i) (c j) := by
    change (∑ d, star (M d i) * M d j) = ∑ d, c i d * c j d
    simp [M]
  exact ⟨Mᴴ*M,Matrix.posSemidef_conjTranspose_mul_self M,
    fun i => (entry i i).trans (hu i), fun i j h => (entry i j).le.trans (he i j h)⟩

theorem weakGram_iff_vectors [Nonempty V] (G : SimpleGraph V) (s : ℝ) :
    (∃ U, WeakGram G s U) ↔ ∃ c : V → V → ℝ, (∀ i, coordDot (c i) (c i)=1) ∧
      ∀ i j, G.Adj i j → coordDot (c i) (c j) ≤ -s := by
  constructor
  · rintro ⟨U,hU⟩
    obtain ⟨c,hc⟩ := exists_coords_of_posSemidef U hU.1
    exact ⟨c,fun i => (hc i i).trans (hU.2.1 i),fun i j e => (hc i j).le.trans (hU.2.2 i j e)⟩
  · rintro ⟨c,hu,he⟩
    exact weakGram_of_vectors G s c hu he

theorem vectorChromatic_isLeast_vectors {G : SimpleGraph V} {a b : V} (edge : G.Adj a b) :
    IsLeast {t : ℝ | 1 < t ∧ ∃ c : V → V → ℝ, (∀ i, coordDot (c i) (c i)=1) ∧
      ∀ i j, G.Adj i j → coordDot (c i) (c j) ≤ -(1/(t-1))} (vectorChromatic G) := by
  letI : Nonempty V := ⟨a⟩
  simpa only [weakGram_iff_vectors] using vectorChromatic_isLeast edge

/-- Alternating the added coordinate turns every scalar link inequality
into a weak dot-product bound, using just one extra coordinate. -/
theorem ScalarConePath.liftWeak {r : ℕ} {b s : ℝ} (p : ScalarConePath r b s)
    [Nonempty V] (G : SimpleGraph V) (U : Matrix V V ℝ) (hU : WeakGram G b U) :
    ∃ Y, WeakGram (generalizedGraph r G) s Y := by
  classical
  obtain ⟨c,hc⟩ := exists_coords_of_posSemidef U hU.1
  let ε (i : ℕ) := (-1:ℝ)^i
  have e2 (i : ℕ) : ε i*ε i=1 := by simp [ε,← mul_pow]
  have es (i : ℕ) : ε i*ε (i+1) = -1 := by simp [ε,pow_succ,← mul_assoc,← mul_pow]
  let layer : ℕ → V → Option V → ℝ := fun i u d =>
    d.elim (ε i * p.x i) (fun v => p.a i*c u v)
  let col : ConeVertex r V → Option V → ℝ := fun v =>
    v.elim (fun d => d.elim (ε r) (fun _ => 0)) (fun u => layer u.1.val u.2)
  have pair i j u v : coordDot (layer i u) (layer j v) =
      (ε i*ε j)*(p.x i*p.x j)+(p.a i*p.a j)*U u v := by
    rw [← hc]
    unfold coordDot
    rw [Fintype.sum_option,Finset.mul_sum]
    simp only [layer,Option.elim_none,Option.elim_some]
    have h : ∀ d, p.a i*c u d*(p.a j*c v d) = p.a i*p.a j*(c u d*c v d) := by intro d; ring
    simp_rw [h]
    ring
  have cap (i : Fin r) (u : V) : coordDot (col (some (i,u))) (col none) =
      ε i.val*ε r*p.x i.val := by
    simp [coordDot,col,layer,Fintype.sum_option] <;> ring
  have cap' (i : Fin r) (u : V) : coordDot (col none) (col (some (i,u))) =
      ε i.val*ε r*p.x i.val := by
    simpa only [coordDot,mul_comm] using cap i u
  have last (i : Fin r) (h : i.val+1=r) : ε i.val*ε r*p.x i.val ≤ -s := by
    have st := p.step i.val i.isLt
    rw [h,p.apex_x,p.apex_a,mul_one,mul_zero,add_zero] at st
    have sign : ε i.val*ε r = -1 :=
      (congrArg (fun n : ℕ => ε i.val*ε n) h.symm).trans (es i.val)
    rw [sign]; linarith
  apply weakGram_of_vectors _ _ col
  · rintro (_ | ⟨i,u⟩)
    · simpa [coordDot,col,Fintype.sum_option] using e2 r
    · change coordDot (layer i.val u) (layer i.val u) = 1
      rw [pair,e2,hU.2.1,one_mul,mul_one]
      simpa [pow_two] using p.unit i.val i.isLt.le
  · rintro (_ | ⟨i,u⟩) (_ | ⟨j,v⟩) h
    · exact False.elim h
    · rw [cap']; exact last j h
    · rw [cap]; exact last i h
    · change coordDot (layer i.val u) (layer j.val v) ≤ -s
      rw [pair]
      have edge := mul_le_mul_of_nonneg_left (hU.2.2 u v h.2)
        (mul_nonneg (p.apos i.val i.isLt.le) (p.apos j.val j.isLt.le))
      rcases h.1 with ⟨hi,hj⟩ | hij | hji
      · rw [hi,hj,e2,one_mul]
        rw [hi,hj] at edge
        nlinarith only [edge,p.base]
      · have sg : ε i.val*ε j.val = -1 := hij ▸ es i.val
        have st := p.step i.val i.isLt
        rw [hij] at st
        rw [sg]; nlinarith only [st,edge]
      · have sg : ε i.val*ε j.val = -1 := by rw [mul_comm,← hji,es]
        have st := p.step j.val j.isLt
        rw [hji] at st
        rw [sg]; nlinarith only [st,edge]

end MycielskiTheta
