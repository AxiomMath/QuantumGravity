import QG.Scalar.Laboratory.Newton.Densities.NewtonScaledDifference
import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinStrongMultiplier

/-! Position multiplication on the Fourier graph with a scaled order-two weight. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Laboratory

open ScalarModel Scattering
open QG.Scalar.Records (rotorSpatialInverse)
open private scaled_multiply_ae scaled_second_difference from QG.Scalar.Laboratory.Newton.Densities.NewtonScaledDifference
open private positionDifference frequencyDifference frequencyDifference_ae
  radianInverse_difference differenceSymbol_bound from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinPositionDifference
open private scalarProduct_norm from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinPositionProduct
open private frequencyDifference_twice_ae frequencySecond_of_bound from
  QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinStrongMultiplier

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 2048

private abbrev V := PiLp 2 (fun _ : Component => ℂ)
private abbrev Wave := Lp V 2 (volume : Measure Space3)

/-- The order-two Fourier graph weight with frequency measured in units of `S`. -/
def newtonTestWave (S : ℝ) (p : Wave) (k : Space3) : V :=
  ((1 + (‖k‖ / S) ^ 2 : ℝ) : ℂ) • p k

private theorem norm_le_test_wave {S : ℝ} (p : Wave) (hp : MemLp (newtonTestWave S p) 2 volume) :
    ‖p‖ ≤ ‖hp.toLp _‖ := by
  refine (Lp.norm_le_mul_norm_of_ae_le_mul (c := 1) ?_).trans_eq (one_mul _)
  filter_upwards [hp.coeFn_toLp] with k hk
  rw [hk, newtonTestWave, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), one_mul]
  exact le_mul_of_one_le_left (norm_nonneg _) (le_add_of_nonneg_right (sq_nonneg _))

private theorem scaled_frequency_differences {S : ℝ} (hS : 0 < S) (p : Wave)
    (hp : MemLp (newtonTestWave S p) 2 volume) (i : Axis) (h : ℝ) :
    ‖frequencyDifference i h p‖ ≤ S * ‖hp.toLp _‖ ∧
    ‖frequencyDifference i h (frequencyDifference i h p)‖ ≤ S ^ 2 * ‖hp.toLp _‖ := by
  have hCoord (k : Space3) : |k i| ≤ ‖k‖ := by
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le k i
  have hScale (k : Space3) : S * (‖k‖ / S) = ‖k‖ := by
    rw [← mul_div_assoc, mul_div_cancel_left₀ _ hS.ne']
  have hWeight (d : ℂ) (k : Space3) {A : ℝ} (hd : ‖d‖ ≤ A * (1 + (‖k‖ / S) ^ 2)) :
      ‖d • p k‖ ≤ A * ‖newtonTestWave S p k‖ := by
    rw [newtonTestWave, norm_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_right hd (norm_nonneg _)).trans_eq (mul_assoc _ _ _)
  constructor
  · apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [frequencyDifference_ae i h p, hp.coeFn_toLp] with k hd hk
    rw [hd, hk]
    refine hWeight _ _ ((differenceSymbol_bound i h k).trans ((hCoord k).trans ?_))
    calc
      ‖k‖ = S * (‖k‖ / S) := (hScale k).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (‖k‖ / S - 1)]) hS.le
  · apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [frequencyDifference_twice_ae i h p, hp.coeFn_toLp] with k hd hk
    rw [hd, hk]
    apply hWeight
    rw [norm_pow]
    calc
      _ ≤ ‖k‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _)
        ((differenceSymbol_bound i h k).trans (hCoord k)) _
      _ = S ^ 2 * (‖k‖ / S) ^ 2 := by rw [← mul_pow, hScale]
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (sq_nonneg _)

/-- A position multiplier with first and second derivatives of size `B * S`
and `B * S²` acts on the scaled Fourier graph with operator bound `13 * B`. -/
theorem newton_scaled_multiplier {S B : ℝ} (hS : 0 < S) (hB : 0 ≤ B) {f : Space3 → ℝ}
    (h₁ : Differentiable ℝ f) (h₂ : Differentiable ℝ (fderiv ℝ f))
    (hf : ∀ b, |f b| ≤ B ∧ ‖fderiv ℝ f b‖ ≤ B * S ∧ ‖fderiv ℝ (fderiv ℝ f) b‖ ≤ B * S ^ 2)
    (p : Wave) (hp : MemLp (newtonTestWave S p) 2 volume) :
    let q := (rotorSpatialInverse V).symm (trialEinsteinCenterMultiply f (rotorSpatialInverse V p))
    ∃ hq : MemLp (newtonTestWave S q) 2 volume, ‖hq.toLp _‖ ≤ 13 * B * ‖hp.toLp _‖ := by
  dsimp only
  let U := rotorSpatialInverse V
  let q := U.symm (trialEinsteinCenterMultiply f (U p))
  let C := 4 * B * ‖hp.toLp _‖
  have hP := norm_le_test_wave p hp
  have hSecond (i : Axis) (t : ℝ) (ht : t ≠ 0) :
      ‖frequencyDifference i t (frequencyDifference i t q)‖ ≤ S ^ 2 * C := by
    calc
      ‖frequencyDifference i t (frequencyDifference i t q)‖ =
          ‖positionDifference i t (positionDifference i t (trialEinsteinCenterMultiply f (U p)))‖ := by
        rw [← U.norm_map (frequencyDifference i t (frequencyDifference i t q))]
        change ‖rotorSpatialInverse V (frequencyDifference i t (frequencyDifference i t q))‖ = _
        rw [radianInverse_difference, radianInverse_difference]
        simp only [q, ← show U = rotorSpatialInverse V from rfl, LinearIsometryEquiv.apply_symm_apply]
      _ ≤ B * ‖frequencyDifference i t (frequencyDifference i t p)‖ +
          2 * (B * S) * ‖frequencyDifference i t p‖ + (B * S ^ 2) * ‖p‖ := by
        simpa only [U, ← radianInverse_difference, LinearIsometryEquiv.norm_map] using
          scaled_second_difference h₁ h₂ hf i ht (U p)
      _ ≤ B * (S ^ 2 * ‖hp.toLp _‖) + 2 * (B * S) * (S * ‖hp.toLp _‖) +
          (B * S ^ 2) * ‖hp.toLp _‖ := by
        obtain ⟨hD₁, hD₂⟩ := scaled_frequency_differences hS p hp i t
        exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hD₂ hB)
          (mul_le_mul_of_nonneg_left hD₁ (by positivity)))
          (mul_le_mul_of_nonneg_left hP (by positivity))
      _ = _ := by dsimp [C]; ring
  choose hM hNorm using fun i => frequencySecond_of_bound i q (C := S ^ 2 * C)
    (by dsimp [C]; positivity) (hSecond i)
  let A : Wave := ∑ i : Axis, (hM i).toLp _
  let a : ℝ := (S ^ 2)⁻¹
  let Z : Wave := (a : ℂ) • A
  have ha : 0 ≤ a := inv_nonneg.mpr (sq_nonneg _)
  have hA : ⇑A =ᵐ[volume] fun k => ∑ i : Axis, (((k i) ^ 2 : ℝ) : ℂ) • q k := by
    apply (Lp.coeFn_finsetSum Finset.univ (fun i => (hM i).toLp _)).trans
    filter_upwards [ae_all_iff.mpr (fun i => (hM i).coeFn_toLp)] with k hk
    simpa only [Finset.sum_apply] using Finset.sum_congr rfl (fun i _ => hk i)
  have hRep : ⇑(q + Z) =ᵐ[volume] newtonTestWave S q := by
    filter_upwards [Lp.coeFn_add q Z, Lp.coeFn_smul (a : ℂ) A, hA] with k hAdd hSmul hSum
    rw [hAdd, Pi.add_apply, show Z k = _ from hSmul, Pi.smul_apply, hSum, ← Finset.sum_smul, smul_smul]
    calc
      _ = (1 + (a : ℂ) * ∑ i : Axis, (((k i) ^ 2 : ℝ) : ℂ)) • q k := by rw [add_smul, one_smul]
      _ = newtonTestWave S q k := by
        rw [newtonTestWave, ← Complex.ofReal_sum, ← Complex.ofReal_mul, ← Complex.ofReal_one,
          ← Complex.ofReal_add, ← EuclideanSpace.real_norm_sq_eq]
        dsimp only [a]
        rw [div_pow, div_eq_mul_inv, mul_comm ((S ^ 2)⁻¹)]
  have hQ := (Lp.memLp (q + Z)).ae_eq hRep
  refine ⟨hQ, ?_⟩
  have hEq : hQ.toLp _ = q + Z := Lp.ext (hQ.coeFn_toLp.trans hRep.symm)
  have hq₀ : ‖q‖ ≤ B * ‖hp.toLp _‖ := by
    have h := scalarProduct_norm (fun b => (hf b).1)
      (scaled_multiply_ae h₁.continuous.measurable (fun b => (hf b).1) (U p))
    rw [U.norm_map] at h
    exact (U.symm.norm_map _).trans_le (h.trans (mul_le_mul_of_nonneg_left hP hB))
  have hAnorm : ‖A‖ ≤ 3 * (S ^ 2 * C) :=
    (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => hNorm i).trans_eq (by simp))
  have hZ : ‖Z‖ ≤ 3 * C := by
    change ‖(a : ℂ) • A‖ ≤ _
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ha]
    refine (mul_le_mul_of_nonneg_left hAnorm ha).trans_eq ?_
    dsimp only [a]
    rw [mul_left_comm _ 3, ← mul_assoc ((S ^ 2)⁻¹), inv_mul_cancel₀ (pow_ne_zero _ hS.ne'), one_mul]
  change ‖hQ.toLp _‖ ≤ _
  rw [hEq]
  exact (norm_add_le _ _).trans ((add_le_add hq₀ hZ).trans_eq (by dsimp [C]; ring))

end QG.Scalar.Laboratory
