import Mathlib.Analysis.Matrix.Order
import QG.Scalar.BlackHoles.Microscopic.Residence.StrictPathVariance

/-! A finite quantum instrument at one source, with substochastic retained words. -/

noncomputable section

open MeasureTheory
open scoped BigOperators Classical ComplexOrder Matrix MatrixOrder Matrix.Norms.Frobenius

namespace QG.Scalar.Microscopic

/-- A finite set of retained word effects at one source. The positive remainder
allows the instrument to omit stopped branches. -/
structure HaarInstrument (n : ℕ) (Word : Type*) [Fintype Word] where
  effect : Word → Matrix (Fin n) (Fin n) ℂ
  effect_pos : ∀ w, (effect w).PosSemidef
  remainder_pos : (1 - ∑ w, effect w).PosSemidef

namespace HaarInstrument

private theorem trace_mul_re_nonneg {n : ℕ} {F ρ : Matrix (Fin n) (Fin n) ℂ}
    (hF : F.PosSemidef) (hρ : ρ.PosSemidef) : 0 ≤ (Matrix.trace (F * ρ)).re := by
  obtain ⟨A, hA⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hρ.nonneg
  rw [hA, ← Matrix.mul_assoc, Matrix.trace_mul_comm]
  change 0 ≤ (Matrix.trace (A * (F * Aᴴ))).re
  rw [← Matrix.mul_assoc]
  exact (Complex.nonneg_iff.mp (hF.mul_mul_conjTranspose_same A).trace_nonneg).1

variable {n : ℕ} {Word : Type*} [Fintype Word] (H : HaarInstrument n Word)

/-- The normalized trace of a word effect. -/
def probability (w : Word) : ℝ := (Matrix.trace (H.effect w)).re / (n : ℝ)

/-- The actual, unnormalized word mass under the shared source mixer. -/
def wordMass (ρ : Matrix (Fin n) (Fin n) ℂ) (u : LevelMixer n) (w : Word) : ℝ :=
  (Matrix.trace (u.valᴴ * H.effect w * u.val * ρ)).re

theorem effect_le_one (w : Word) : (1 - H.effect w).PosSemidef := by
  have herase : (∑ v ∈ Finset.univ.erase w, H.effect v).PosSemidef := by
    exact Matrix.posSemidef_sum _ (fun v _ => H.effect_pos v)
  have heq : (1 - ∑ v, H.effect v) + (∑ v ∈ Finset.univ.erase w, H.effect v) = 1 - H.effect w := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ w)]
    abel
  rw [← heq]
  exact H.remainder_pos.add herase

theorem probability_nonneg (w : Word) : 0 ≤ H.probability w :=
  div_nonneg (Complex.nonneg_iff.mp (H.effect_pos w).trace_nonneg).1 (Nat.cast_nonneg n)

theorem probability_sum_le_one : ∑ w, H.probability w ≤ 1 := by
  by_cases hn : n = 0
  · simp [probability, hn]
  · have h := (Complex.nonneg_iff.mp H.remainder_pos.trace_nonneg).1
    rw [Matrix.trace_sub, Matrix.trace_one, Complex.sub_re] at h
    simp only [Matrix.trace_sum, Complex.re_sum, Fintype.card_fin, Complex.natCast_re] at h
    simp only [probability, ← Finset.sum_div]
    exact (div_le_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))).2 (by linarith)

theorem probability_le_one (w : Word) : H.probability w ≤ 1 :=
  (Finset.single_le_sum (fun v _ => H.probability_nonneg v) (Finset.mem_univ w)).trans
    H.probability_sum_le_one

theorem wordMass_nonneg {ρ : Matrix (Fin n) (Fin n) ℂ} (hρ : ρ.PosSemidef)
    (u : LevelMixer n) (w : Word) : 0 ≤ H.wordMass ρ u w :=
  trace_mul_re_nonneg ((H.effect_pos w).conjTranspose_mul_mul_same u.val) hρ

theorem wordMass_sum_le {ρ : Matrix (Fin n) (Fin n) ℂ} (hρ : ρ.PosSemidef)
    (u : LevelMixer n) : ∑ w, H.wordMass ρ u w ≤ (Matrix.trace ρ).re := by
  have h : 0 ≤ (Matrix.trace ((u.valᴴ * (1 - ∑ w, H.effect w) * u.val) * ρ)).re :=
    trace_mul_re_nonneg (H.remainder_pos.conjTranspose_mul_mul_same u.val) hρ
  have hunit : u.valᴴ * u.val = 1 := Matrix.UnitaryGroup.star_mul_self u
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hunit, Matrix.one_mul,
    Matrix.mul_sum, Matrix.sum_mul, Matrix.trace_sub, Matrix.trace_sum, Complex.sub_re,
    Complex.re_sum] at h
  exact sub_nonneg.mp h

theorem wordMass_le {ρ : Matrix (Fin n) (Fin n) ℂ} (hρ : ρ.PosSemidef)
    (u : LevelMixer n) (w : Word) : H.wordMass ρ u w ≤ (Matrix.trace ρ).re :=
  (Finset.single_le_sum (fun v _ => H.wordMass_nonneg hρ u v) (Finset.mem_univ w)).trans
    (H.wordMass_sum_le hρ u)

theorem continuous_wordMass (w : Word) :
    Continuous (fun z : Matrix (Fin n) (Fin n) ℂ × LevelMixer n => H.wordMass z.1 z.2 w) := by
  have hu : Continuous (fun z : Matrix (Fin n) (Fin n) ℂ × LevelMixer n => z.2.val) :=
    continuous_subtype_val.comp continuous_snd
  exact Complex.continuous_re.comp
    (((hu.matrix_conjTranspose.matrix_mul continuous_const).matrix_mul hu).matrix_mul
      continuous_fst).matrix_trace

theorem continuous_wordMass_apply {X : Type*} [TopologicalSpace X]
    {ρ : X → Matrix (Fin n) (Fin n) ℂ} {u : X → LevelMixer n}
    (hρ : Continuous ρ) (hu : Continuous u) (w : Word) :
    Continuous (fun x => H.wordMass (ρ x) (u x) w) := by
  have hval : Continuous (fun x => (u x).val) := continuous_subtype_val.comp hu
  exact Complex.continuous_re.comp
    (((hval.matrix_conjTranspose.matrix_mul continuous_const).matrix_mul hval).matrix_mul hρ).matrix_trace

theorem wordMass_mean {ρ : Matrix (Fin n) (Fin n) ℂ} (hρ : ρ.PosSemidef) (w : Word) :
    (∫ u, H.wordMass ρ u w ∂levelMixerHaar n) = H.probability w * (Matrix.trace ρ).re := by
  have hcont : Continuous (fun u : LevelMixer n => Matrix.trace (u.valᴴ * H.effect w * u.val * ρ)) :=
    (((continuous_subtype_val.matrix_conjTranspose.matrix_mul continuous_const).matrix_mul
      continuous_subtype_val).matrix_mul continuous_const).matrix_trace
  change (∫ u : LevelMixer n, (Matrix.trace (u.valᴴ * H.effect w * u.val * ρ)).re
    ∂levelMixerHaar n) = _
  have hρtrace : Matrix.trace ρ = (((Matrix.trace ρ).re : ℝ) : ℂ) :=
    Complex.ext rfl (Complex.nonneg_iff.mp hρ.trace_nonneg).2.symm
  have hFtrace : Matrix.trace (H.effect w) = (((Matrix.trace (H.effect w)).re : ℝ) : ℂ) :=
    Complex.ext rfl (Complex.nonneg_iff.mp (H.effect_pos w).trace_nonneg).2.symm
  calc
    _ = (∫ u : LevelMixer n, Matrix.trace (u.valᴴ * H.effect w * u.val * ρ) ∂levelMixerHaar n).re :=
      integral_re (μ := levelMixerHaar n)
        (hcont.integrable_of_hasCompactSupport (.of_compactSpace _))
    _ = _ := by
      rw [mixerHaarTrace_mean, hρtrace, hFtrace, ← Complex.ofReal_natCast, ← Complex.ofReal_div,
        ← Complex.ofReal_mul, Complex.ofReal_re]
      rfl

/-- The centered word error at its actual incoming mass. -/
def wordError (ρ : Matrix (Fin n) (Fin n) ℂ) (u : LevelMixer n) (w : Word) : ℝ :=
  H.wordMass ρ u w - H.probability w * (Matrix.trace ρ).re

theorem abs_wordError_le {ρ : Matrix (Fin n) (Fin n) ℂ} (hρ : ρ.PosSemidef)
    (u : LevelMixer n) (w : Word) : |H.wordError ρ u w| ≤ (Matrix.trace ρ).re := by
  have hm := (Complex.nonneg_iff.mp hρ.trace_nonneg).1
  have hnonneg := mul_nonneg (H.probability_nonneg w) hm
  have hle := mul_le_mul_of_nonneg_right (H.probability_le_one w) hm
  rw [one_mul] at hle
  have ha := H.wordMass_nonneg hρ u w
  have hb := H.wordMass_le hρ u w
  rw [wordError, abs_le]
  exact ⟨by linarith, by linarith⟩

private theorem continuous_sq_div_of_abs_le {X : Type*} [TopologicalSpace X]
    {g m : X → ℝ} (hg : Continuous g) (hm : Continuous m)
    (hbound : ∀ x, |g x| ≤ m x) : Continuous (fun x => (g x) ^ 2 / m x) := by
  have hm₀ (x) : 0 ≤ m x := (abs_nonneg _).trans (hbound x)
  have hle (x) : (g x) ^ 2 / m x ≤ m x := by
    by_cases hzero : m x = 0
    · simp [hzero]
    · apply (div_le_iff₀ (lt_of_le_of_ne (hm₀ x) (Ne.symm hzero))).2
      simpa only [sq_abs, pow_two (m x)] using
        (pow_le_pow_left₀ (abs_nonneg _) (hbound x) 2)
  refine continuous_iff_continuousAt.mpr fun x => ?_
  by_cases hzero : m x = 0
  · have hlim : Filter.Tendsto m (nhds x) (nhds 0) := hzero ▸ hm.continuousAt
    have hs : Filter.Tendsto (fun y => (g y) ^ 2 / m y) (nhds x) (nhds 0) :=
      tendsto_const_nhds.squeeze hlim (fun y => div_nonneg (sq_nonneg _) (hm₀ y)) hle
    simpa [ContinuousAt, hzero] using hs
  · exact (hg.continuousAt.pow 2).div hm.continuousAt hzero

/-- Squared word error divided by incoming mass is continuous even at
zero mass. -/
theorem continuous_wordErrorDivMass {X : Type*} [TopologicalSpace X]
    {ρ : X → Matrix (Fin n) (Fin n) ℂ} {u : X → LevelMixer n}
    (hρ : Continuous ρ) (hu : Continuous u) (hp : ∀ x, (ρ x).PosSemidef) (w : Word) :
    Continuous (fun x => (H.wordError (ρ x) (u x) w) ^ 2 / (Matrix.trace (ρ x)).re) := by
  have hm : Continuous (fun x => (Matrix.trace (ρ x)).re) := Complex.continuous_re.comp hρ.matrix_trace
  have hscore := H.continuous_wordMass_apply hρ hu w
  have herr : Continuous (fun x => H.wordError (ρ x) (u x) w) := hscore.sub (continuous_const.mul hm)
  exact continuous_sq_div_of_abs_le herr hm (fun x => H.abs_wordError_le (hp x) (u x) w)

section Conditional

variable {Level : Type*} [Fintype Level] {dimension : Level → ℕ} {s : Level}

set_option maxHeartbeats 1000000 in
/-- A fresh source draw sees the actual incoming positive matrix fixed. -/
theorem conditional_wordMass_mean (I : HaarInstrument (dimension s) Word)
    (ρ : MixerTuple dimension → Matrix (Fin (dimension s)) (Fin (dimension s)) ℂ)
    (hc : Continuous ρ) (hp : ∀ z, (ρ z).PosSemidef)
    (hfresh : ∀ z u, ρ (Function.update z s u) = ρ z) (w : Word) :
    (∫ z, I.wordMass (ρ z) (z s) w ∂mixerTupleHaar dimension) =
      I.probability w * ∫ z, (Matrix.trace (ρ z)).re ∂mixerTupleHaar dimension := by
  let f (z : MixerTuple dimension) := I.wordMass (ρ z) (z s) w
  have hcont : Continuous f := I.continuous_wordMass_apply hc (continuous_apply s) w
  change (∫ z, f z ∂mixerTupleHaar dimension) = _
  calc
    _ = ∫ z, ∫ u, f (Function.update z s u) ∂levelMixerHaar (dimension s)
        ∂mixerTupleHaar dimension := mixerTupleHaar_integral_update hcont s
    _ = ∫ z, I.probability w * (Matrix.trace (ρ z)).re ∂mixerTupleHaar dimension := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
      simp only [f, hfresh, Function.update_self]
      exact I.wordMass_mean (hp z) w
    _ = _ := integral_const_mul _ _

/-- The Haar squared-error charge normalized by incoming mass. It extends
continuously by zero at zero-mass prefixes. -/
theorem conditional_wordErrorDivMass_le (I : HaarInstrument (dimension s) Word)
    (hn : 2 ≤ dimension s)
    (ρ : MixerTuple dimension → Matrix (Fin (dimension s)) (Fin (dimension s)) ℂ)
    (hc : Continuous ρ) (hp : ∀ z, (ρ z).PosSemidef)
    (hfresh : ∀ z u, ρ (Function.update z s u) = ρ z) (w : Word) :
    let m (z : MixerTuple dimension) := (Matrix.trace (ρ z)).re
    (∫ z, (I.wordError (ρ z) (z s) w) ^ 2 / m z ∂mixerTupleHaar dimension) ≤
      (2 * I.probability w / (dimension s : ℝ)) * ∫ z, m z ∂mixerTupleHaar dimension := by
  let m (z : MixerTuple dimension) := (Matrix.trace (ρ z)).re
  have hm : Continuous m := Complex.continuous_re.comp hc.matrix_trace
  have hm₀ (z) : 0 ≤ m z := (Complex.nonneg_iff.mp (hp z).trace_nonneg).1
  have hratio := I.continuous_wordErrorDivMass hc (continuous_apply s) hp w
  change (∫ z, (I.wordError (ρ z) (z s) w) ^ 2 / m z ∂mixerTupleHaar dimension) ≤ _
  rw [mixerTupleHaar_integral_update hratio s, ← integral_const_mul]
  refine integral_mono_of_nonneg
    (Filter.Eventually.of_forall fun z => integral_nonneg fun u => div_nonneg (sq_nonneg _) (hm₀ _))
    ((hm.const_mul _).integrable_of_hasCompactSupport (.of_compactSpace _))
    (Filter.Eventually.of_forall fun z => ?_)
  simp only [hfresh, Function.update_self]
  change (∫ u, (I.wordError (ρ z) u w) ^ 2 / m z ∂levelMixerHaar (dimension s)) ≤
    (2 * I.probability w / (dimension s : ℝ)) * m z
  rw [integral_div]
  by_cases hzero : m z = 0
  · rw [hzero, div_zero, mul_zero]
  · apply (div_le_iff₀ (lt_of_le_of_ne (hm₀ z) (Ne.symm hzero))).2
    have h := mixerHaarPositiveWordVariance_le hn (I.effect_pos w) (I.effect_le_one w) (hp z)
    change (∫ u, (I.wordError (ρ z) u w) ^ 2 ∂levelMixerHaar (dimension s)) ≤
      (2 * I.probability w / (dimension s : ℝ)) * m z ^ 2 at h
    simpa only [← mul_assoc, pow_two (m z), m] using h

end Conditional
end HaarInstrument
end QG.Scalar.Microscopic
