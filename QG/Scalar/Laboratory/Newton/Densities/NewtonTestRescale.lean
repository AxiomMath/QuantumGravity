import QG.Scalar.Laboratory.Newton.Densities.NewtonTestPhase

/-! The scaled test norm bounds the strong phase after dilation. -/

noncomputable section

namespace QG.Scalar.Laboratory

open ScalarModel Boson Scattering Canonical.BH.RegularFlow Geometry.Dirichlet
open QG.Scalar.Geometry (coordinates_norm_le_xNorm dilatedEnergy)
open QG.Scalar.Geometry.NativeCoefficientPlacedCover (dilatedEnergy_X_of_pos)
open private weakHilbert weakNorm from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear
open private physical_dilation_pair from QG.Scalar.Laboratory.Newton.Flow.NewtonPhaseDilationPair
open private dilatedEnergy_eq_weighted from QG.Scalar.Geometry.Radial.Evolution.RadialStationaryDilation

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

/-- The strong norm is bounded by the scaled physical test norm times
the square root of the dilation. -/
theorem newton_test_dilation {s : ℝ} (hs : 0 < s) (x : ↥freeSpace) :
    ‖newtonPhaseDilation hs x‖ ≤ Real.sqrt s * ‖newtonTestPhase s x‖ := by
  obtain ⟨v, hv, hx⟩ := freeSpace_realize x.property
  let w := weightedAmp v (fun k => 1 + (‖k‖/s)^2)
  obtain ⟨hw, hNorm⟩ := newton_test_phase_physical s hv
  change Amplitude w at hw
  change ‖newtonTestPhase s (newtonPoint v)‖ = normAmp w at hNorm
  have hWeight : xWeight 2 (dilatedEnergy s v) = dilatedEnergy s w := by
    funext k i
    have hk : 1 + (‖s • k‖/s)^2 = bracket k ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg hs.le, mul_div_cancel_left₀ _ hs.ne',
        bracket, Real.sq_sqrt (by positivity)]
    simp only [xWeight, weightedAmp, w, dilatedEnergy, Pi.smul_apply,
      Complex.real_smul, hk, mul_left_comm]
  have hwDil : Amplitude (dilatedEnergy s w) := by
    rw [dilatedEnergy_eq_weighted hs]
    simpa only [Complex.coe_smul] using
      amplitude_smul (Real.sqrt s : ℂ) (dilate_valid hs hw)
  have hPhysical : normAmp (dilatedEnergy s w) = Real.sqrt s * normAmp w := by
    have hPair := physical_dilation_pair hs w w
    rw [pair_norm_sq hwDil, pair_norm_sq hw, ← Complex.ofReal_pow, ← Complex.ofReal_pow,
      ← Complex.ofReal_mul] at hPair
    apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mp
    rw [mul_pow, Real.sq_sqrt hs.le]
    exact Complex.ofReal_injective hPair
  rw [← (Subtype.ext hx : trialStrongPoint hv = x), newtonPhaseDilation_apply hs hv,
    ← newton_point_eq hv, hNorm]
  exact (coordinates_norm_le_xNorm (dilatedEnergy_X_of_pos hs hv).1).trans_eq
    (by rw [xNorm, hWeight, hPhysical])

private theorem test_phase_change (x : ↥freeSpace) {S s : ℝ} (hS : S ≠ 0) (hs : s ≠ 0) :
    newtonTestPhase s x =
      (1 - (S/s)^2) • weakHilbert x + (S/s)^2 • newtonTestPhase S x := by
  have hCoeff : (S/s)^2 * (S⁻¹)^2 = (s⁻¹)^2 := by
    field_simp
  have hWeak : (1 - (S/s)^2) + (S/s)^2 * (1 - (S⁻¹)^2) = 1 - (s⁻¹)^2 := by
    rw [mul_sub, mul_one, hCoeff]
    ring
  simp only [newtonTestPhase, smul_add, smul_smul, hCoeff]
  rw [add_left_comm, ← add_smul, hWeak]

/-- For a test with the improved weak bound, dilation at S²/u
gives a gain of the square root of the low frequency. -/
theorem newton_test_rescale (x : ↥freeSpace) {u S A : ℝ}
    (hu : 0 < u) (hUS : u ≤ S) (_hS₁ : S ≤ 1) (hA : 0 ≤ A)
    (hWeak : weakNorm x ≤ (u/S) * A) (hTest : ‖newtonTestPhase S x‖ ≤ A) :
    ∃ (s : ℝ) (hs : 0 < s), ‖newtonPhaseDilation hs x‖ ≤ 3 * Real.sqrt u * A := by
  have hS : 0 < S := hu.trans_le hUS
  let s := S^2/u
  have hs : 0 < s := by unfold s; positivity
  have hRatio : S/s = u/S := by
    unfold s
    field_simp
  have hR₀ : 0 ≤ u/S := by positivity
  have hR₁ : u/S ≤ 1 := (div_le_iff₀ hS).mpr (by simpa using hUS)
  have hR₂ : (u/S)^2 ≤ u/S := by
    rw [pow_two]
    exact mul_le_of_le_one_right hR₀ hR₁
  have hScaled : ‖newtonTestPhase s x‖ ≤ 2 * ((u/S) * A) := by
    rw [test_phase_change x hS.ne' hs.ne', hRatio]
    have hCoeff : 0 ≤ 1 - (u/S)^2 := sub_nonneg.mpr (hR₂.trans hR₁)
    calc
      _ ≤ ‖(1 - (u/S)^2) • weakHilbert x‖ + ‖(u/S)^2 • newtonTestPhase S x‖ :=
        norm_add_le _ _
      _ = (1 - (u/S)^2) * weakNorm x + (u/S)^2 * ‖newtonTestPhase S x‖ := by
        simp only [weakNorm, norm_smul, Real.norm_of_nonneg hCoeff,
          Real.norm_of_nonneg (sq_nonneg _)]
      _ ≤ weakNorm x + (u/S) * A :=
        add_le_add (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ (sq_nonneg _)))
          ((mul_le_mul_of_nonneg_left hTest (sq_nonneg _)).trans
            (mul_le_mul_of_nonneg_right hR₂ hA))
      _ ≤ _ := by linarith only [hWeak]
  have hSqrt : Real.sqrt s * (u/S) = Real.sqrt u := by
    have hRoot : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu
    rw [show Real.sqrt s = S / Real.sqrt u by
      unfold s; rw [Real.sqrt_div (sq_nonneg S), Real.sqrt_sq hS.le]]
    calc
      _ = u / Real.sqrt u := by field_simp
      _ = _ := (div_eq_iff hRoot.ne').mpr (Real.mul_self_sqrt hu.le).symm
  refine ⟨s, hs, (newton_test_dilation hs x).trans ?_⟩
  calc
    _ ≤ Real.sqrt s * (2 * ((u/S) * A)) :=
      mul_le_mul_of_nonneg_left hScaled (Real.sqrt_nonneg _)
    _ = 2 * Real.sqrt u * A := by rw [← hSqrt]; ring
    _ ≤ _ := by gcongr; norm_num

end QG.Scalar.Laboratory
