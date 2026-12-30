import QG.Canonical.InstalledSupply
import QG.Boson.LegActions
import QG.Boson.Products
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Exact symplectic normalization on the real and imaginary parts of
a finite working plane. The one-particle pairing uses Lebesgue measure. -/

noncomputable section
open Filter MeasureTheory
open scoped Classical ComplexConjugate

namespace QG.Scalar.Laboratory
open ScalarModel Boson QG.Canonical.InstalledSupply

variable {ι : Type} [Fintype ι]

/-- The mixed canonical pairing of the actual cutoff amplitudes. -/
def workingGram (q p : ι → Amp) : Matrix ι ι ℝ :=
  fun i j => 2 * (pairAmp (q i) (p j)).im

private def mixColumns (M : Matrix ι ι ℝ) (p : ι → Amp) (j : ι) : Amp :=
  ∑ i, M i j • p i

/-- Invert the mixed pairing by a basis change on the momentum slots. -/
def correctMomentum (q p : ι → Amp) : ι → Amp :=
  mixColumns (workingGram q p)⁻¹ p

private theorem amplitude_finset_sum {α : Type} (u : α → Amp) (s : Finset α)
    (h : ∀ i ∈ s, Amplitude (u i)) : Amplitude (∑ i ∈ s, u i) := by
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      refine ⟨fun _ => MemLp.zero, .of_forall ?_⟩
      intro k
      simp [Screen]
  | insert i s hi ih =>
      rw [Finset.sum_insert hi]
      exact amplitude_add (h i (Finset.mem_insert_self ..))
        (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private theorem mixedAmplitude (M : Matrix ι ι ℝ) (p : ι → Amp)
    (hp : ∀ i, Amplitude (p i)) (j : ι) : Amplitude (mixColumns M p j) :=
  amplitude_finset_sum _ _ fun i _ => Complex.coe_smul (M i j) (p i) ▸ amplitude_smul _ (hp i)

theorem correctMomentum_amplitude (q p : ι → Amp) (hp : ∀ i, Amplitude (p i)) (j : ι) :
    Amplitude (correctMomentum q p j) := mixedAmplitude _ p hp j

theorem correctMomentum_vanish (q p : ι → Amp) {k : Space3}
    (h : ∀ i, p i k = 0) (j : ι) : correctMomentum q p j k = 0 := by
  unfold correctMomentum mixColumns
  simp [Finset.sum_apply, Pi.smul_apply, h]

private theorem pair_finset_sum {α : Type} (u : α → Amp) (s : Finset α)
    {f : Amp} (hf : Amplitude f) (hu : ∀ i ∈ s, Amplitude (u i)) :
    pairAmp f (∑ i ∈ s, u i) = ∑ i ∈ s, pairAmp f (u i) := by
  induction s using Finset.induction_on with
  | empty => simp [pairAmp]
  | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi,
        pair_add_right (hu i (Finset.mem_insert_self ..))
          (amplitude_finset_sum _ _ fun j hj => hu j (Finset.mem_insert_of_mem hj)) hf,
        ih fun j hj => hu j (Finset.mem_insert_of_mem hj)]

private theorem pair_mixed (M : Matrix ι ι ℝ) (p : ι → Amp) {f : Amp}
    (hf : Amplitude f) (hp : ∀ i, Amplitude (p i)) (j : ι) :
    pairAmp f (mixColumns M p j) = ∑ i, (M i j : ℂ) * pairAmp f (p i) := by
  unfold mixColumns
  rw [pair_finset_sum _ _ hf]
  · exact Finset.sum_congr rfl fun i _ => by
      simpa only [Complex.coe_smul] using pair_smul_right (M i j : ℂ) f (p i)
  · intro i _
    simpa only [Complex.coe_smul] using amplitude_smul (M i j : ℂ) (hp i)

/-- The real correction preserves complex orthogonality to any exterior
amplitude that pairs to zero with every input momentum. -/
theorem pair_correctMomentum_zero (q p : ι → Amp) {f : Amp}
    (hf : Amplitude f) (hp : ∀ i, Amplitude (p i))
    (h : ∀ i, pairAmp f (p i) = 0) (j : ι) :
    pairAmp f (correctMomentum q p j) = 0 := by
  rw [correctMomentum, pair_mixed _ _ hf hp]
  simp [h]

private theorem mate_mixed (M : Matrix ι ι ℝ) (p : ι → Amp)
    (hp : ∀ j, realMate (p j) = p j) (j : ι) :
    realMate (mixColumns M p j) = mixColumns M p j := by
  ext k a
  simp only [realMate, mixColumns, Finset.sum_apply, map_sum, Pi.smul_apply,
    Complex.real_smul, map_mul, Complex.conj_ofReal]
  exact Finset.sum_congr rfl fun i _ =>
    congrArg ((M i j : ℂ) * ·) (congrFun (congrFun (hp i) k) a)

private theorem self_pair_im_zero {a b : Amp} (s : ℝ) (hs : s = 1 ∨ s = -1)
    (ha : realMate a = s • a) (hb : realMate b = s • b) :
    (pairAmp a b).im = 0 := by
  have h := mate_pair a b
  rw [ha, hb, ← Complex.coe_smul, ← Complex.coe_smul, pair_smul_left, pair_smul_right] at h
  rcases hs with rfl | rfl <;> simp only [Complex.ofReal_one, map_one, one_mul,
    Complex.ofReal_neg, map_neg, neg_mul, mul_neg, neg_neg] at h <;>
    have hi := congrArg Complex.im h <;> rw [Complex.conj_im] at hi <;> linarith

private theorem mixColumns_comp (M N : Matrix ι ι ℝ) (p : ι → Amp) :
    mixColumns N (mixColumns M p) = mixColumns (M * N) p := by
  funext j
  simp only [mixColumns, Finset.smul_sum, Matrix.mul_apply, Finset.sum_smul, smul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by rw [mul_comm]

private theorem mixColumns_one (p : ι → Amp) : mixColumns 1 p = p := by
  funext j
  simp [mixColumns, Matrix.one_apply, ite_smul]

/-- For an invertible mixed Gram, the corrected momentum and unchanged
configuration form one exact canonical frame and span the same real
plane. The mate parities ensure each separate block has zero skew. -/
theorem workingCorrection (q p : ι → Amp)
    (hq : ∀ i, Amplitude (q i)) (hp : ∀ i, Amplitude (p i))
    (hqParity : ∀ i, realMate (q i) = (-1 : ℝ) • q i)
    (hpParity : ∀ i, realMate (p i) = p i)
    (hG : IsUnit (workingGram q p).det) :
    Shift q (correctMomentum q p) ∧
      sameSpan q (correctMomentum q p) q p := by
  let M := (workingGram q p)⁻¹
  change Shift q (mixColumns M p) ∧ sameSpan q (mixColumns M p) q p
  refine ⟨⟨fun i => ⟨hq i, mixedAmplitude M p hp i⟩, fun i j => ⟨?_, ?_, ?_⟩⟩, ?_⟩
  · exact self_pair_im_zero (-1) (Or.inr rfl) (hqParity i) (hqParity j)
  · exact self_pair_im_zero 1 (Or.inl rfl) (by simpa using mate_mixed M p hpParity i)
      (by simpa using mate_mixed M p hpParity j)
  · have hMatrix := congrFun (congrFun (Matrix.mul_nonsing_inv _ hG) i) j
    simp only [Matrix.mul_apply, workingGram, Matrix.one_apply] at hMatrix
    rw [pair_mixed M p (hq i) hp, Complex.im_sum, Finset.mul_sum]
    convert hMatrix using 1
    apply Finset.sum_congr rfl
    intro k _
    simp [Complex.mul_im, M]
    ring
  · have hspan (K : Matrix ι ι ℝ) (v : ι → Amp) :
        Submodule.span ℝ (Set.range q ∪ Set.range (mixColumns K v)) ≤
          Submodule.span ℝ (Set.range q ∪ Set.range v) := by
      apply Submodule.span_le.mpr
      rintro _ (⟨i, rfl⟩ | ⟨j, rfl⟩)
      · exact Submodule.subset_span (Or.inl (Set.mem_range_self i))
      · exact Submodule.sum_smul_mem _ _ fun i _ =>
          Submodule.subset_span (Or.inr (Set.mem_range_self i))
    have hinv : mixColumns (workingGram q p) (mixColumns M p) = p := by
      rw [mixColumns_comp, Matrix.nonsing_inv_mul _ hG, mixColumns_one]
    have hback := hspan (workingGram q p) (mixColumns M p)
    rw [hinv] at hback
    intro f
    rw [le_antisymm (hspan M p) hback]

end QG.Scalar.Laboratory
