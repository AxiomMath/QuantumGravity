import QG.Scalar.Geometry.CalibrationNative.NativePreparedScalarCurrent
import QG.Scalar.Geometry.Radial.Mesh.RadialCompactProjection
import QG.Scalar.Geometry.Radial.Mesh.RadialActivationFourierPrice
import QG.Scalar.Geometry.CalibrationNative.NativeLaunchMismatch
import QG.Scalar.Geometry.Radial.Evolution.RadialADMPhysicalFloor
import QG.Scalar.Geometry.CalibrationNative.NativeScalarFourierPair
import QG.Scalar.Geometry.Flow.WordNorm
import QG.Scalar.Geometry.Normalization.PriorGaussianWhiteLaw

/-! Fourier energy and occupation of the actual clock references. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Geometry

open ScalarModel Boson
open ScalarModel.BH (units e₀ active r decay)
open QG.Canonical.BH
open QG.Canonical.BH.FractionSymbol (scalar)
open scoped InnerProductSpace
open QG.Canonical.ClockMargins (referencePath)
open QG.Scalar.Fields
open private dilate_one_eq from QG.Scalar.Geometry.Normalization.PriorGaussianWhiteLaw
open private normAmp_congr from QG.Scalar.Geometry.Spacetime.Restart
open private smooth_amplitude from QG.Scalar.Geometry.CalibrationNative.NativePreparedScalarCurrent

variable {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}

/-- The integrated scalar source gives the same free energy norm used
by the dyadic clock, with the exact normalization factor. -/
theorem scalarSliceEnergy_eq_two_energy {y : Amp} (hy : SmoothEnergy y)
    (hs : ScalarOnly y) : scalarSliceEnergy y = 2 * e₀ y := by
  have ha := smooth_amplitude hy
  have hh := Dirichlet.scalar_flat_pair_eq hy hy hs
  simp only [← pow_two] at hh
  have hRe : 0 ≤ (pairAmp y y).re := by
    rw [← ampLp_inner ha ha, inner_self_eq_norm_sq_to_K]
    simp only [RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, Complex.ofReal_re]
    positivity
  rw [e₀, normAmp, Real.sq_sqrt hRe]
  simpa only [scalarSliceEnergy, add_comm] using hh

/-- The canonical reference has a uniform positive Fourier energy
from the launch date through the entire future. On compact dates
the ADM normalization forces a nonzero scalar source. The canonical
throat asymptotic gives the floor on the rest of the future. -/
theorem continuation_clock_energy_floor (A : Continuation g J) (t₀ : ℝ) :
    ∃ b > (0 : ℝ), ∀ t ≥ t₀, b ≤ e₀ (A.y t) := by
  obtain ⟨T,hT⟩ := eventually_atTop.1 (A.throat.eventually_ge_atTop 1)
  obtain ⟨d,hd,m,hm,hFloor⟩ :=
    continuation_scalarSliceEnergy_floor A (K := Icc t₀ T) isCompact_Icc
  refine ⟨min 1 (m/2), lt_min one_pos (half_pos hm), fun t ht => ?_⟩
  by_cases h : T ≤ t
  · exact (min_le_left _ _).trans (hT t h)
  · have he := hFloor t ⟨ht, (lt_of_not_ge h).le⟩ (A.y t) (A.lift t).2.1
        (by simpa only [sub_self, xNorm_zero] using hd)
    rw [scalarSliceEnergy_eq_two_energy (A.lift t).2.1 (A.lift t).1] at he
    exact (min_le_right _ _).trans (by linarith only [he])

private theorem clock_amplitude_le_of_infrared (A : Continuation g J) (t : ℝ)
    {B C : ℝ} (hC : 0 ≤ C) (hEnergy : xNorm 0 (A.y t) ≤ B)
    (hPoint : ∀ᵐ k ∂(volume : Measure Space3), 0 < ‖k‖ → ‖k‖ ≤ 1 →
      ‖toAmp units (A.y t) k sc‖ ≤ C * (1 + |Real.log ‖k‖|) / Real.sqrt ‖k‖) :
    normAmp (toAmp units (A.y t)) ≤
      3 * C * Real.sqrt (∫ k, shellMajorant 0 k ^ 2) + (Real.sqrt units.hbar)⁻¹ * B := by
  let D := 3 * C * Real.sqrt (∫ k, shellMajorant 0 k ^ 2) + (Real.sqrt units.hbar)⁻¹ * B
  let y := A.y t
  have hy := (A.lift t).2.1
  have hf := (A.lift t).2.2.1
  have hScalar : toAmp units y =ᵐ[volume] scalar (toAmp units y) := by
    filter_upwards [(A.lift t).1] with k hk
    funext a
    rcases a with ⟨i,j⟩ | ⟨⟩
    · change (Real.sqrt (units.hbar * ‖k‖))⁻¹ • y k (tt i j) = 0
      rw [show y k (tt i j) = 0 from hk i j, smul_zero]
    · rfl
  have hTail := scalar_dyadic_infrared_tail_of_pointwise (fun k => toAmp units y k sc) 0
    hC (hf.1 sc).aestronglyMeasurable hPoint
  norm_num at hTail
  change normAmp (toAmp units y) ≤ D
  rw [normAmp_congr hScalar, normAmp_scalar_eq_lpNorm hf]
  exact (NativeCoefficientPlacedCover.scalar_toAmp_L2_le_low_add_xNorm (hy 0) hf one_pos).trans
    (by
      have hHigh := mul_le_mul_of_nonneg_left hEnergy (inv_nonneg.mpr (Real.sqrt_nonneg units.hbar))
      simpa only [D, mul_one] using add_le_add hTail hHigh)

/-- The paid slice decay and order-zero Fourier energy give a linear
bound for the ordinary physical amplitude on the same reference. -/
theorem continuation_clock_amplitude_le_of_decay :
    ∃ K ≥ (0 : ℝ), ∀ (A : Continuation g J) (t : ℝ) {B : ℝ}, 0 ≤ B →
      (∀ n ≤ 2, decay (A.y t) n B) → xNorm 0 (A.y t) ≤ B →
      normAmp (toAmp units (A.y t)) ≤ K * B := by
  obtain ⟨C,hC,hFourier⟩ := continuation_native_radial_euler_of_decay
    (P := P) (δ := δ) (J := J) (g := g)
  let Q := Real.sqrt (∫ k, shellMajorant 0 k ^ 2)
  let H := (Real.sqrt units.hbar)⁻¹
  refine ⟨3 * (H * C) * Q + H, by dsimp only [Q,H]; positivity, fun A t B hB hDecay hEnergy => ?_⟩
  obtain ⟨F,hF,hNative⟩ := hFourier A t hB (hDecay 0 (by decide))
    (hDecay 1 (by decide)) (hDecay 2 (by decide))
  have hA : active 1 0 := by norm_num [active,r]
  have h := hNative 1 0 hA
  have hPoint : ∀ᵐ k ∂(volume : Measure Space3), 0 < ‖k‖ → ‖k‖ ≤ 1 →
      ‖toAmp units (A.y t) k sc‖ ≤ (H * C * B) * (1 + |Real.log ‖k‖|) / Real.sqrt ‖k‖ := by
    filter_upwards [h] with k hk hpos _
    simp only [native,r,pow_zero,div_one,dilate_one_eq,one_smul,one_pow,one_mul,one_div] at hk
    rw [hk, norm_smul, Real.norm_of_nonneg (by positivity)]
    have hBound := (hF _ hpos).2.1
    have hFactor : 0 ≤ H * (Real.sqrt ‖k‖)⁻¹ := by dsimp only [H]; positivity
    calc
      _ ≤ H * (Real.sqrt ‖k‖)⁻¹ * (C * B) :=
        mul_le_mul_of_nonneg_left hBound hFactor
      _ = (H * C * B) / Real.sqrt ‖k‖ := by ring
      _ ≤ _ := div_le_div_of_nonneg_right
        (le_mul_of_one_le_right (by dsimp only [H]; positivity)
          (le_add_of_nonneg_right (abs_nonneg (Real.log ‖k‖)))) (Real.sqrt_nonneg _)
  refine (clock_amplitude_le_of_infrared A t (C := H * C * B)
    (by dsimp only [H]; positivity) hEnergy hPoint).trans_eq ?_
  dsimp only [Q,H]
  ring

end QG.Scalar.Geometry
