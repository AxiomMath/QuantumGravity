import QG.Scalar.Fields.Energy.Traces.RegularEnergyInverseShearFit
import QG.Scalar.Geometry.CalibrationNative.NativeAperture
import QG.Scalar.Geometry.CalibrationNative.PhysicalClockLowAmplitude
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! Uniform coefficient prices for the free part of the native fitted energy. -/

noncomputable section

open Function MeasureTheory
open scoped ContDiff InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson QG.Canonical.BH.FractionSymbol
open QG.Scalar.Geometry NativeAperture DifferenceProof

open private ampLp_sum from QG.Scalar.Geometry.Normalization.EpochProjection
open private taper_interval from QG.Scalar.Geometry.Radial.Evolution.RadialQuantifiedWidth
open private weighted_amp_of_bound normAmp_weighted_le
  from QG.Scalar.Geometry.CalibrationNative.PhysicalClockLowAmplitude

local instance : InnerProductSpace ℝ RealFrameAmbient := InnerProductSpace.complexToReal

/-- In the projected coefficient sup norm, the exact tapered free term
has derivative price (2^n (hbar b)d^2max(1,C)^2) on the coefficient ball
of radius (C), and its derivatives above degree two vanish. -/
theorem regularEnergyNativeFree_coeff_price {s : Schedule} {j : ℕ} (S : Stage s j) :
    let E := fun p : Coeff S => regularEnergyNativeFree S (amplitude S p)
    ContDiff ℝ ∞ E ∧ ∀ n p {C : ℝ}, ‖p‖ ≤ C →
      ‖iteratedFDeriv ℝ n E p‖ ≤
        (if n ≤ 2 then (2 : ℝ) ^ n else 0) *
          (units.hbar * s.band j) * (S.modes.d : ℝ) ^ 2 * max 1 C ^ 2 := by
  intro E
  let w (k : Space3) := Real.sqrt (units.hbar * ‖k‖) * S.taper ‖k‖
  let K := Real.sqrt (units.hbar * s.band j)
  have hBand : 0 < s.band j := (s.slow s.band (by simp)).2.2 j
  have hK : 0 ≤ K := Real.sqrt_nonneg _
  have ht : Continuous S.taper := by
    have hc : Continuous (fun t => 1 - (1 - S.taper t)) :=
      continuous_const.sub (S.taperStep.2.1 0).continuous
    simpa only [sub_sub_cancel] using hc
  have hw : Measurable w := by unfold w; fun_prop
  have hWeight (k : Space3) : |w k| ≤ K := by
    by_cases h : s.band j ≤ ‖k‖
    · have hz : S.taper ‖k‖ = 0 := by linarith [S.taperStep.2.2.2.2 _ h]
      simp [w, hz, hK]
    · obtain ⟨h₀, h₁⟩ := taper_interval S ‖k‖
      rw [abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) h₀)]
      exact (mul_le_of_le_one_right (Real.sqrt_nonneg _) h₁).trans
        (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (le_of_not_ge h) units.quantum.le))
  let b (i : Fin S.modes.d) := weightedAmp (S.modes.b i) w
  have hb (i : Fin S.modes.d) : Amplitude (b i) :=
    weighted_amp_of_bound (S.modes.valid i) hw hK hWeight
  let Lc : Coeff S →L[ℂ] RealFrameAmbient :=
    LinearMap.toContinuousLinearMap
      { toFun := fun p => ∑ i, p i • ampLp (b i)
        map_add' := fun p q => by simp [add_smul, Finset.sum_add_distrib]
        map_smul' := fun a p => by simp [Finset.smul_sum, smul_smul] }
  let L := Lc.restrictScalars ℝ
  have hL : ‖L‖ ≤ (S.modes.d : ℝ) * K := by
    apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (Nat.cast_nonneg _) hK)
    intro p
    change ‖∑ i, p i • ampLp (b i)‖ ≤ _
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _i : Fin S.modes.d, ‖p‖ * K := by
        apply Finset.sum_le_sum
        intro i _
        rw [norm_smul, ampLp_norm (hb i)]
        have hi := normAmp_weighted_le (S.modes.valid i) hw hK hWeight
        have hone : normAmp (S.modes.b i) = 1 := by simp [normAmp, S.modes.ortho]
        rw [hone, mul_one] at hi
        exact mul_le_mul (norm_le_pi_norm p i) hi
          (by rw [← ampLp_norm (hb i)]; exact norm_nonneg _) (norm_nonneg _)
      _ = _ := by simp; ring
  have hEq (p : Coeff S) : E p = ‖L p‖ ^ 2 := by
    have hW : toEnergy units (weightedAmp (amplitude S p) fun k => S.taper ‖k‖) =
        ∑ i, p i • b i := by
      funext k z
      simp only [toEnergy, weightedAmp, NativeAperture.amplitude, b, w, Complex.real_smul,
        Pi.smul_apply, Finset.sum_apply, Finset.mul_sum, Complex.ofReal_mul, smul_eq_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
    have hTerms (i : Fin S.modes.d) : Amplitude (p i • b i) := amplitude_smul _ (hb i)
    rw [show E p = e₀ _ from rfl, hW, e₀, ← ampLp_norm (amplitudeSum _ fun i _ => hTerms i),
      ampLp_sum _ _ hTerms]
    change ‖∑ i, ampLp (p i • b i)‖ ^ 2 = ‖∑ i, p i • ampLp (b i)‖ ^ 2
    congr 2
    exact Finset.sum_congr rfl fun i _ => ampLp_smul (p i) (hb i)
  have hFun : E = fun p => innerSL ℝ (L p) (L p) := by
    funext p
    rw [hEq, innerSL_apply_apply, real_inner_self_eq_norm_sq]
  refine ⟨by rw [show E = fun p => ‖L p‖ ^ 2 from funext hEq]; exact L.contDiff.norm_sq ℝ, ?_⟩
  intro n p C hp
  let T := (S.modes.d : ℝ) * K * max 1 C
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hLinZero (m : ℕ) (hm : 2 ≤ m) : ‖iteratedFDeriv ℝ m L p‖ = 0 := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [show 2 + k = (k + 1) + 1 by omega, ← norm_iteratedFDeriv_fderiv]
    rw [show fderiv ℝ (⇑L) = fun _ => L from funext fun _ => L.fderiv,
      iteratedFDeriv_const_of_ne (by omega : k + 1 ≠ 0), Pi.zero_apply]
    exact norm_zero (E := ContinuousMultilinearMap ℝ (fun _ : Fin (k + 1) => Coeff S)
      (Coeff S →L[ℝ] RealFrameAmbient))
  have hLin (m : ℕ) : ‖iteratedFDeriv ℝ m L p‖ ≤ T := by
    match m with
    | 0 =>
      rw [norm_iteratedFDeriv_zero]
      exact (L.le_opNorm p).trans
        (mul_le_mul hL (hp.trans (le_max_right _ _)) (norm_nonneg _) (by positivity))
    | 1 =>
      rw [norm_iteratedFDeriv_one, L.fderiv]
      exact hL.trans (le_mul_of_one_le_right (by positivity) (le_max_left _ _))
    | m + 2 => rw [hLinZero _ (by omega)]; exact hT
  rw [hFun]
  have hProduct := (innerSL ℝ).norm_iteratedFDeriv_le_of_bilinear_of_le_one
    (L.contDiff (n := (n : ℕ∞ω))) L.contDiff p le_rfl (norm_innerSL_le ℝ)
  by_cases hn : n ≤ 2
  · have hSum : (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ)) = (2 : ℝ) ^ n := by
      exact_mod_cast Nat.sum_range_choose n
    calc
      _ ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * T ^ 2 := by
        refine hProduct.trans (Finset.sum_le_sum fun i _ => ?_)
        rw [mul_assoc, pow_two]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul (hLin i) (hLin (n - i))
            (norm_nonneg (iteratedFDeriv ℝ (n - i) L p)) hT) (Nat.cast_nonneg _)
      _ = _ := by
        rw [← Finset.sum_mul, hSum, ite_eq_left hn]
        simp only [T, mul_pow]
        rw [show K ^ 2 = units.hbar * s.band j from Real.sq_sqrt
          (mul_nonneg units.quantum.le hBand.le)]
        ring
  · have hSum : (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
          ‖iteratedFDeriv ℝ i L p‖ * ‖iteratedFDeriv ℝ (n - i) L p‖) = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        by_cases h : 2 ≤ i
        · simp [hLinZero i h]
        · simp [hLinZero (n - i) (by omega)]
    rw [ite_eq_right hn, zero_mul, zero_mul, zero_mul]
    exact hProduct.trans_eq hSum

end QG.Scalar.Fields
