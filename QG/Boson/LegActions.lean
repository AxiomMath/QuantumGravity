import QG.ScalarModel.Fock
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! Dilation, scalar sign and conjugate reflection on one-particle amplitudes. -/

noncomputable section
open Filter MeasureTheory
open scoped ComplexConjugate ENNReal

namespace QG.Boson
open ScalarModel

variable {f g : Amp} {L : ℝ}

private theorem memLp_dilation_arg {a : Space3 → ℂ} (ha : MemLp a 2 volume) (hL : L ≠ 0) :
    MemLp (fun k => a (L • k)) 2 volume := by
  apply MemLp.comp_of_map _ (measurable_const_smul L).aemeasurable
  rw [Measure.map_addHaar_smul volume hL]
  exact ha.smul_measure ENNReal.ofReal_ne_top

theorem dilate_valid (hL : 0 < L) (hf : Amplitude f) : Amplitude (dilate L f) := by
  refine ⟨fun i => ?_, ?_⟩
  · exact (memLp_dilation_arg (hf.1 i) hL.ne').const_smul ((L ^ (3 / 2 : ℝ) : ℝ) : ℂ)
  · filter_upwards [(Measure.quasiMeasurePreserving_smul (volume : Measure Space3) hL.ne').ae hf.2] with k hk
    obtain ⟨hs, ht, hp⟩ := hk
    simp only [Screen, dilate]
    refine ⟨fun i j => by rw [hs i j], ?_, fun j => ?_⟩
    · rw [← Finset.mul_sum, ht, mul_zero]
    · have h := hp j
      simp only [PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul, mul_assoc, ← Finset.mul_sum] at h
      have hzero := (mul_eq_zero.mp h).resolve_left (Complex.ofReal_ne_zero.mpr hL.ne')
      simp only [mul_left_comm _ (↑(L ^ (3 / 2 : ℝ)) : ℂ), ← Finset.mul_sum, hzero, mul_zero]

theorem dilate_pair (hL : 0 < L) (f g : Amp) :
    pairAmp (dilate L f) (dilate L g) = pairAmp f g := by
  let P (k : Space3) := ∑ i, conj (f k i) * g k i
  have hsq : L ^ (3 / 2 : ℝ) * L ^ (3 / 2 : ℝ) = L ^ (3 : ℕ) := by
    rw [← Real.rpow_add hL, show (3 / 2 : ℝ) + 3 / 2 = 3 by norm_num]
    exact Real.rpow_natCast L 3
  calc
    pairAmp (dilate L f) (dilate L g) = ∫ k, (L ^ (3 : ℕ) : ℝ) • P (L • k) := by
      apply integral_congr_ae
      refine Eventually.of_forall fun k => ?_
      change (∑ i, conj (dilate L f k i) * dilate L g k i) = ((L ^ (3 : ℕ) : ℝ) : ℂ) * P (L • k)
      simp only [dilate, map_mul, Complex.conj_ofReal, P, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [← hsq, Complex.ofReal_mul]
      ring
    _ = (L ^ (3 : ℕ) : ℝ) • ((L ^ (3 : ℕ) : ℝ)⁻¹ • ∫ k, P k) := by
      rw [integral_smul, Measure.integral_comp_smul_of_nonneg volume P L (hR := hL.le),
        finrank_euclideanSpace_fin]
    _ = pairAmp f g := by
      rw [smul_smul, mul_inv_cancel₀ (pow_ne_zero _ hL.ne'), one_smul]
      rfl

theorem dilate_inverse (hL : 0 < L) (f : Amp) : dilate L (dilate L⁻¹ f) = f := by
  have hcoef : L ^ (3 / 2 : ℝ) * L⁻¹ ^ (3 / 2 : ℝ) = 1 := by
    rw [← Real.rpow_neg_eq_inv_rpow, ← Real.rpow_add hL]
    simp
  funext k i
  rw [dilate, dilate, smul_smul, inv_mul_cancel₀ hL.ne', one_smul, ← mul_assoc,
    ← Complex.ofReal_mul, hcoef, Complex.ofReal_one, one_mul]

private theorem tt_ne_sc (i j : Axis) : tt i j ≠ sc := by
  simp [tt, sc]

theorem sign_valid (hf : Amplitude f) : Amplitude (signAmp f) := by
  refine ⟨fun i => ?_, ?_⟩
  · by_cases hi : i = sc
    · simp only [signAmp, ite_eq_left hi]
      exact (hf.1 i).neg
    · simpa only [signAmp, ite_eq_right hi] using hf.1 i
  · filter_upwards [hf.2] with k hk
    simpa only [Screen, signAmp, tt_ne_sc, ite_false] using hk

theorem sign_pair (f g : Amp) : pairAmp (signAmp f) (signAmp g) = pairAmp f g := by
  apply integral_congr_ae
  refine Eventually.of_forall fun k => Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i = sc <;> simp [signAmp, hi]

theorem sign_involutive : Function.Involutive signAmp := by
  intro f
  funext k i
  by_cases hi : i = sc <;> simp [signAmp, hi]

private theorem reflection_preserving :
    MeasurePreserving (fun k : Space3 => -k) volume volume :=
  Measure.measurePreserving_neg volume

theorem mate_valid (hf : Amplitude f) : Amplitude (realMate f) := by
  refine ⟨fun i => ?_, ?_⟩
  · exact ((hf.1 i).comp_measurePreserving reflection_preserving).star
  · filter_upwards [reflection_preserving.quasiMeasurePreserving.ae hf.2] with k hk
    obtain ⟨hs, ht, hp⟩ := hk
    simp only [Screen, realMate]
    refine ⟨fun i j => by rw [hs i j], ?_, fun j => ?_⟩
    · rw [← map_sum, ht, map_zero]
    · have hzero : ∑ i, (k i : ℂ) * f (-k) (tt i j) = 0 := by
        simpa only [PiLp.neg_apply, Complex.ofReal_neg, neg_mul, Finset.sum_neg_distrib, neg_eq_zero]
          using hp j
      simpa only [map_sum, map_mul, Complex.conj_ofReal, map_zero] using congrArg (starRingEnd ℂ) hzero

theorem mate_pair (f g : Amp) : pairAmp (realMate f) (realMate g) = conj (pairAmp f g) := by
  change (∫ k, ∑ i, conj (realMate f k i) * realMate g k i) =
    conj (∫ k, ∑ i, conj (f k i) * g k i)
  rw [← integral_conj]
  calc
    _ = ∫ k : Space3, conj (∑ i, conj (f (-k) i) * g (-k) i) := by
      apply integral_congr_ae
      exact Eventually.of_forall fun k => by simp [realMate, map_sum, map_mul]
    _ = _ := integral_neg_eq_self (fun k : Space3 => conj (∑ i, conj (f k i) * g k i)) volume

theorem mate_involutive : Function.Involutive realMate := by
  intro f
  funext k i
  simp [realMate]

end QG.Boson
