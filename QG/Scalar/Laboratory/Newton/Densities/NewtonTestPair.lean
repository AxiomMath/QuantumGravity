import QG.Scalar.Laboratory.Newton.Densities.NewtonTestPhase

/-! The inverse-frequency pairing against a rescaled strong test. -/

noncomputable section

open Filter MeasureTheory
open scoped ComplexConjugate

namespace QG.Scalar.Laboratory

open ScalarModel Boson Scattering Canonical.BH.RegularFlow Geometry.Dirichlet
open private weakNorm_physical weakNorm from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear
open private pointMul pointMul_bound from QG.Scalar.Fields.Operators.Infrared

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

private theorem test_frequency_norm {v : Amp} (hv : X 2 v) {u S A : ℝ}
    (hu : 0 < u) (hS : 0 < S) (hS₁ : S ≤ 1) (hA : 0 ≤ A)
    (hWeak : normAmp v ≤ (u/S) * A) (hTest : ‖newtonTestPhase S (newtonPoint v)‖ ≤ A) :
    Amplitude (weightedAmp v fun k => ‖k‖) ∧
      normAmp (weightedAmp v fun k => ‖k‖) ≤ 2 * Real.sqrt u * A := by
  let t := Real.sqrt u
  let B := S / t
  let D := t * S
  have ht : 0 < t := Real.sqrt_pos.mpr hu
  have hB : 0 < B := div_pos hS ht
  have hD : 0 ≤ D := mul_nonneg ht.le hS.le
  let w := weightedAmp v (fun k => 1 + (‖k‖/S)^2)
  let M (k : Space3) := B + D * (1 + (‖k‖/S)^2)
  obtain ⟨hw, hNorm⟩ := newton_test_phase_physical S hv
  change Amplitude w at hw
  have hwNorm : normAmp w ≤ A := hNorm.symm.trans_le hTest
  have hMajorEq : weightedAmp v M = B • v + D • w := by
    funext k
    change (B + D * (1 + (‖k‖/S)^2)) • v k = B • v k + D • ((1 + (‖k‖/S)^2) • v k)
    rw [add_smul, smul_smul]
  have hvA := (amplitude_norm_of_X hv).1
  have hBV : Amplitude (B • v) := by
    simpa only [Complex.coe_smul] using amplitude_smul (B : ℂ) hvA
  have hDW : Amplitude (D • w) := by
    simpa only [Complex.coe_smul] using amplitude_smul (D : ℂ) hw
  have hMajor : Amplitude (weightedAmp v M) := hMajorEq.symm ▸ amplitude_add hBV hDW
  have hMajorNorm : normAmp (weightedAmp v M) ≤ B * normAmp v + D * normAmp w := by
    rw [hMajorEq, ← ampLp_norm (amplitude_add hBV hDW), ampLp_add hBV hDW]
    have hMove {a : ℝ} {z : Amp} (hz : Amplitude z) :
        ampLp (a • z) = (a : ℂ) • ampLp z := by
      simpa only [Complex.coe_smul] using ampLp_smul (a : ℂ) hz
    rw [hMove hvA, hMove hw]
    refine (norm_add_le _ _).trans_eq ?_
    rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hB.le, Real.norm_of_nonneg hD, ampLp_norm hvA, ampLp_norm hw]
  have hSymbol (k : Space3) : ‖(‖k‖ : ℂ)‖ ≤ 1 * ‖(M k : ℂ)‖ := by
    rw [one_mul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg k), Complex.norm_real,
      Real.norm_of_nonneg (show 0 ≤ M k from
        add_nonneg hB.le (mul_nonneg hD (by positivity)))]
    have hYoung : ‖k‖ ≤ B + B⁻¹ * ‖k‖^2 := by
      apply le_of_mul_le_mul_left _ hB
      rw [mul_add, ← mul_assoc, mul_inv_cancel₀ hB.ne', one_mul]
      nlinarith only [sq_nonneg (B - ‖k‖), sq_nonneg B, sq_nonneg ‖k‖]
    have hCoeff : D * (‖k‖/S)^2 = B⁻¹ * ‖k‖^2 := by
      unfold D B
      field_simp
    unfold M
    rw [mul_add, mul_one, hCoeff]
    linarith only [hYoung, hD]
  have convertWeight (a : Space3 → ℝ) :
      pointMul (fun k => (a k : ℂ)) v = weightedAmp v a := by
    funext k
    simp only [pointMul, weightedAmp, Complex.coe_smul]
  have hMajor' : Amplitude (pointMul (fun k => (M k : ℂ)) v) := by
    rwa [convertWeight]
  obtain ⟨hFreq, hCompare⟩ := pointMul_bound (w := fun k => (‖k‖ : ℂ)) hvA
    (Complex.continuous_ofReal.measurable.comp measurable_norm) hMajor' hSymbol
  rw [convertWeight (fun k => ‖k‖)] at hFreq
  rw [convertWeight (fun k => ‖k‖), convertWeight M, one_mul] at hCompare
  have hPrice : B * (u/S) = t := by
    calc
      _ = u/t := by unfold B; field_simp
      _ = t := (div_eq_iff ht.ne').mpr (Real.mul_self_sqrt hu.le).symm
  refine ⟨hFreq, ?_⟩
  calc
    _ ≤ B * normAmp v + D * normAmp w := hCompare.trans hMajorNorm
    _ ≤ B * ((u/S) * A) + D * A :=
      add_le_add (mul_le_mul_of_nonneg_left hWeak hB.le) (mul_le_mul_of_nonneg_left hwNorm hD)
    _ = t * A + D * A := by rw [← mul_assoc, hPrice]
    _ ≤ t * A + t * A := add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right ht.le hS₁) hA)
    _ = 2 * t * A := by ring

/-- The inverse-frequency norm of the energy controls the pairing
against a test with improved weak norm and bounded scale-S norm. -/
theorem newton_test_pair (x : ↥freeSpace) {u S A : ℝ} {y : Amp}
    (hu : 0 < u) (hUS : u ≤ S) (hS₁ : S ≤ 1) (hA : 0 ≤ A)
    (hWeak : weakNorm x ≤ (u/S) * A) (hTest : ‖newtonTestPhase S x‖ ≤ A)
    (hy : X 2 y) (hyW : Amplitude (weightAmp newtonInverseFrequency y)) :
    |trialWeakPhasePair (newtonPoint y) x| ≤
      4 * normAmp (weightAmp newtonInverseFrequency y) * Real.sqrt u * A := by
  obtain ⟨v, hv, hvx⟩ := freeSpace_realize x.property
  have hX : newtonPoint v = x := (newton_point_eq hv).trans (Subtype.ext hvx)
  have hvWeak : normAmp v ≤ (u/S) * A := by
    rwa [← weakNorm_physical hv, ← newton_point_eq hv, hX]
  have hvTest : ‖newtonTestPhase S (newtonPoint v)‖ ≤ A := by rwa [hX]
  obtain ⟨hFreq, hNorm⟩ := test_frequency_norm hv hu (hu.trans_le hUS) hS₁ hA hvWeak hvTest
  have hPair : pairAmp y v =
      pairAmp (weightAmp newtonInverseFrequency y) (weightedAmp v fun k => ‖k‖) := by
    apply integral_congr_ae
    filter_upwards [Measure.ae_ne (volume : Measure Space3) (0 : Space3)] with k hk
    apply Finset.sum_congr rfl
    intro i _
    simp only [weightAmp, weightedAmp, Pi.smul_apply, Complex.real_smul, smul_eq_mul,
      map_mul, map_inv₀, Complex.conj_ofReal, newtonInverseFrequency, Complex.ofReal_inv]
    have hK : (‖k‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hk)
    symm
    calc
      _ = ((‖k‖ : ℂ)⁻¹ * (‖k‖ : ℂ)) * (conj (y k i) * v k i) := by ring
      _ = _ := by rw [inv_mul_cancel₀ hK, one_mul]
  rw [← hX, newton_point_eq hy, newton_point_eq hv, trialWeakPhasePair_physical hy hv,
    hPair, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  calc
    _ ≤ 2 * (normAmp (weightAmp newtonInverseFrequency y) *
        normAmp (weightedAmp v fun k => ‖k‖)) :=
      mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans (pair_bound hyW hFreq)) (by norm_num)
    _ ≤ 2 * (normAmp (weightAmp newtonInverseFrequency y) * (2 * Real.sqrt u * A)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hNorm (Real.sqrt_nonneg _)) (by norm_num)
    _ = _ := by ring

end QG.Scalar.Laboratory
