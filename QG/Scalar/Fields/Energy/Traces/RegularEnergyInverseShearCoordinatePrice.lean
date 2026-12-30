import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedBoundsError
import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledGeometry
import QG.Scalar.Geometry.Flow.LinearizedAxis
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! Polynomial derivative prices for the exact prepared coherent coordinates. -/

noncomputable section
open Filter Set MeasureTheory Metric
open scoped Topology ContDiff InnerProductSpace Nat

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Canonical QG.Canonical.BH QG.Canonical.BH.RegularFlow
  QG.Canonical.BH.FractionSymbol QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
  NativeAperture NativeAntiWickCoherent NativeMeshInputSymbol
open ScalarModel.BH (Schedule units r)

open private taperedDilatedEnergy taperedDilatedEnergy_congr regularEnergyTaperedConfiguration
  taperedDilatedEnergy_xNorm_le compactScale_pos compactScale_fourier_loss compactScale_sqrt_four
  from QG.Scalar.Fields.Energy.Traces.RegularEnergyInverseShearAnnularMesh
open private tangent_coordinates_congr from QG.Scalar.Geometry.Flow.TangentLaws
open private translateMap translateMap_coordinates from QG.Scalar.Geometry.Flow.LinearizedAxis
open private scheduled_amplitude_norm scheduled_amplitude_norm_le
  from QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledGeometry

set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 4

variable {s : Schedule} {j : ℕ}

private def coefficientSynthesis (S : Stage s j) : Coeff S →ₗ[ℝ] Amp where
  toFun := amplitude S
  map_add' p q := by
    simp only [NativeAperture.amplitude, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' a p := by
    change (∑ i, (a • p i) • S.modes.b i) = a • ∑ i, p i • S.modes.b i
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => smul_assoc a (p i) (S.modes.b i)

private def coefficientShift (S : Stage s j) : Coeff S →L[ℝ] ↥realFrameSpace := by
  let T : Coeff S →ₗ[ℝ] ↥realFrameSpace :=
    { toFun := fun p => shift (coefficientSynthesis S p)
      map_add' := fun p q => by
        rw [map_add]
        exact shift_add (amplitude_valid S p) (amplitude_valid S q)
      map_smul' := fun a p => by
        rw [map_smul]
        change shift (a • amplitude S p) = a • shift (amplitude S p)
        simpa only [Complex.coe_smul] using shift_smul a (amplitude_valid S p) }
  exact T.mkContinuous (2 * (S.modes.d : ℝ)) fun p =>
    (shift_bound (amplitude_valid S p)).trans
      ((mul_le_mul_of_nonneg_left (scheduled_amplitude_norm_le S p) (by norm_num)).trans_eq
        (by ring))

private theorem coefficientShift_norm_le (S : Stage s j) :
    ‖coefficientShift S‖ ≤ 2 * (S.modes.d : ℝ) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro p
  change ‖shift (amplitude S p)‖ ≤ _
  exact (shift_bound (amplitude_valid S p)).trans
    ((mul_le_mul_of_nonneg_left (scheduled_amplitude_norm_le S p) (by norm_num)).trans_eq
      (by ring))

private def taperedPhaseRate (H : ℝ) (m : ℕ) : ℝ :=
  Real.sqrt H * H ^ m * 2 ^ m * Real.sqrt units.hbar

private theorem taperedPhaseRate_nonneg (H : ℝ) (m : ℕ) (hH : 0 ≤ H) : 0 ≤ taperedPhaseRate H m := by
  unfold taperedPhaseRate
  positivity

private theorem band_ge_one (s : Schedule) (j : ℕ) : 1 ≤ s.band j := by
  have hr : 1 ≤ r j := one_le_pow₀ (by norm_num)
  linarith [s.aperture j, Real.log_nonneg hr]

private theorem recentered_tapered_coordinates_le (S : Stage s j) {H L : ℝ}
    (hH : 1 ≤ H) (hL : L ∈ Icc H⁻¹ H) (x : Space3) (m : ℕ) {f : Amp} (hf : Amplitude f) :
    ‖translateMap x (coordinates m (taperedDilatedEnergy S L f))‖ ≤
      taperedPhaseRate H m * s.band j ^ (m + 1) * normAmp f := by
  obtain ⟨hX, hNorm⟩ := taperedDilatedEnergy_xNorm_le S (compactScale_pos hH hL) m hf
  rw [translateMap_coordinates x hX]
  have hb := band_ge_one s j
  have hb₀ : 0 ≤ s.band j := zero_le_one.trans hb
  have hRoot : Real.sqrt (1 + (s.band j) ^ 2) ≤ 2 * s.band j := by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by positivity, ?_⟩
    nlinarith [sq_nonneg (s.band j - 1)]
  have hRoot' : Real.sqrt (units.hbar * s.band j) ≤ Real.sqrt units.hbar * s.band j := by
    rw [Real.sqrt_mul units.quantum.le]
    apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
    exact (Real.sqrt_le_iff.mpr ⟨hb₀, (le_mul_of_one_le_left hb₀ hb).trans_eq (by ring)⟩)
  refine (coordinates_norm_le_xNorm (X_translate hX x)).trans ?_
  rw [xNorm_translate]
  refine hNorm.trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
  calc
    _ ≤ Real.sqrt H * H ^ m * ((2 * s.band j) ^ m * (Real.sqrt units.hbar * s.band j)) :=
      mul_le_mul (compactScale_fourier_loss hH hL m)
        (mul_le_mul (pow_le_pow_left₀ (Real.sqrt_nonneg _) hRoot m) hRoot'
          (Real.sqrt_nonneg _) (pow_nonneg (by positivity) _))
        (by positivity) (by positivity [zero_le_one.trans hH])
    _ = _ := by rw [taperedPhaseRate, mul_pow, pow_succ]; ring

private def coefficientTaper (S : Stage s j) {H L : ℝ}
    (hH : 1 ≤ H) (hL : L ∈ Icc H⁻¹ H) (x : Space3) (m : ℕ) : Coeff S →L[ℝ] Phase := by
  let T := taperedDilatedEnergy S L
  let L₀ : Coeff S →ₗ[ℝ] Phase :=
    { toFun := fun p => translateMap x (coordinates m (T (coefficientSynthesis S p)))
      map_add' := fun p q => by
        rw [map_add, map_add]
        change translateMap x (coordinates m (T (amplitude S p) + T (amplitude S q))) = _
        rw [coordinates_add
          (taperedDilatedEnergy_xNorm_le S (compactScale_pos hH hL) m (amplitude_valid S p)).1
          (taperedDilatedEnergy_xNorm_le S (compactScale_pos hH hL) m (amplitude_valid S q)).1, map_add]
        rfl
      map_smul' := fun a p => by
        rw [map_smul, map_smul]
        change translateMap x (coordinates m (a • T (amplitude S p))) = _
        rw [coordinates_smul a (taperedDilatedEnergy_xNorm_le S (compactScale_pos hH hL) m (amplitude_valid S p)).1, map_smul]
        rfl }
  exact L₀.mkContinuous (taperedPhaseRate H m * s.band j ^ (m + 1) * (S.modes.d : ℝ)) fun p =>
    (recentered_tapered_coordinates_le S hH hL x m (amplitude_valid S p)).trans
      ((mul_le_mul_of_nonneg_left (scheduled_amplitude_norm_le S p)
        (mul_nonneg (taperedPhaseRate_nonneg H m (zero_le_one.trans hH)) (pow_nonneg (zero_le_one.trans (band_ge_one s j)) _))).trans_eq
        (by ring))

private theorem coefficientTaper_norm_le (S : Stage s j) {H L : ℝ}
    (hH : 1 ≤ H) (hL : L ∈ Icc H⁻¹ H) (x : Space3) (m : ℕ) :
    ‖coefficientTaper S hH hL x m‖ ≤ taperedPhaseRate H m * s.band j ^ (m + 1) * (S.modes.d : ℝ) := by
  have hK : 0 ≤ taperedPhaseRate H m * s.band j ^ (m + 1) :=
    mul_nonneg (taperedPhaseRate_nonneg H m (zero_le_one.trans hH)) (pow_nonneg (zero_le_one.trans (band_ge_one s j)) _)
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hK (Nat.cast_nonneg _))
  intro p
  change ‖translateMap x (coordinates m (taperedDilatedEnergy S L (amplitude S p)))‖ ≤ _
  exact (recentered_tapered_coordinates_le S hH hL x m (amplitude_valid S p)).trans
    ((mul_le_mul_of_nonneg_left (scheduled_amplitude_norm_le S p) hK).trans_eq (by ring))

private theorem recentered_configuration_norm_le (S : Stage s j) {H L : ℝ}
    (hH : 1 ≤ H) (hL : L ∈ Icc H⁻¹ H) (x : Space3) (m : ℕ) (u : ↥realFrameSpace) :
    ‖translateMap x (regularEnergyTaperedConfiguration S (compactScale_pos hH hL) m u)‖ ≤
      taperedPhaseRate H m * s.band j ^ (m + 1) * ‖u‖ := by
  have he : normAmp (configuration u) = ‖u‖ := by
    rw [normAmp, config_pair, Complex.ofReal_re, real_inner_self_eq_norm_sq,
      Real.sqrt_sq (norm_nonneg _)]
  change ‖translateMap x (coordinates m (taperedDilatedEnergy S L (configuration u)))‖ ≤ _
  rw [← he]
  exact recentered_tapered_coordinates_le S hH hL x m (config_valid u)

private theorem annularRiesz_norm_le {lo hi : ℝ} (D : RegularEnergyAnnularCubic units lo hi)
    (u v : ↥realFrameSpace) :
    ‖regularEnergyAnnularRiesz D u v‖ ≤ (3 / units.hbar * ‖D.form‖) * ‖u‖ * ‖v‖ := by
  let w := regularEnergyAnnularRiesz D u v
  have hScale : 0 ≤ 3 / units.hbar := div_nonneg (by norm_num) units.quantum.le
  have hDual : ‖D.form u v‖ ≤ ‖D.form‖ * ‖u‖ * ‖v‖ :=
    ((D.form u).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (D.form.le_opNorm u) (norm_nonneg v))
  change ‖w‖ ≤ _
  by_cases hw : ‖w‖ = 0
  · rw [hw]
    exact mul_nonneg (mul_nonneg (mul_nonneg hScale (norm_nonneg _)) (norm_nonneg _))
      (norm_nonneg _)
  apply le_of_mul_le_mul_right _ (lt_of_le_of_ne (norm_nonneg w) (Ne.symm hw))
  calc
    ‖w‖ * ‖w‖ = ⟪w, w⟫_ℝ := by rw [real_inner_self_eq_norm_sq, pow_two]
    _ = (3 / units.hbar) * D.form u v w := regularEnergyAnnularRiesz_inner D u v w
    _ ≤ (3 / units.hbar) * (‖D.form u v‖ * ‖w‖) :=
      mul_le_mul_of_nonneg_left ((Real.le_norm_self _).trans ((D.form u v).le_opNorm w)) hScale
    _ ≤ (3 / units.hbar) * ((‖D.form‖ * ‖u‖ * ‖v‖) * ‖w‖) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hDual (norm_nonneg w)) hScale
    _ = _ := by ring

private theorem annularCorrection_le (S : Stage s j) {lo hi H L : ℝ}
    (D : RegularEnergyAnnularCubic units lo hi) (hH : 1 ≤ H) (hL : L ∈ Icc H⁻¹ H)
    (x : Space3) (m : ℕ) (u v : ↥realFrameSpace) :
    ‖translateMap x (regularEnergyTaperedConfiguration S (compactScale_pos hH hL) m (regularEnergyAnnularRiesz D u v))‖ ≤
      (taperedPhaseRate H m * s.band j ^ (m + 1) * (3 / units.hbar * ‖D.form‖)) * ‖u‖ * ‖v‖ := by
  refine (recentered_configuration_norm_le S hH hL x m _).trans ?_
  have hK : 0 ≤ taperedPhaseRate H m * s.band j ^ (m + 1) :=
    mul_nonneg (taperedPhaseRate_nonneg H m (zero_le_one.trans hH)) (pow_nonneg (zero_le_one.trans (band_ge_one s j)) _)
  exact ((mul_le_mul_of_nonneg_left (annularRiesz_norm_le D u v) hK)).trans_eq (by ring)

private def annularCorrection (S : Stage s j) {lo hi H L : ℝ}
    (D : RegularEnergyAnnularCubic units lo hi) (hH : 1 ≤ H) (hL : L ∈ Icc H⁻¹ H)
    (x : Space3) (m : ℕ) : ↥realFrameSpace →L[ℝ] ↥realFrameSpace →L[ℝ] Phase := by
  let C := (translateMap x).comp (regularEnergyTaperedConfiguration S (compactScale_pos hH hL) m)
  let T := LinearMap.mk₂ ℝ (fun u v => C (regularEnergyAnnularRiesz D u v))
    (by
      intro u u' v
      rw [← map_add C]
      apply congrArg C
      apply ext_inner_right ℝ
      intro w
      simp only [inner_add_left, regularEnergyAnnularRiesz_inner, map_add, add_apply, mul_add])
    (by
      intro a u v
      rw [← map_smul C]
      apply congrArg C
      apply ext_inner_right ℝ
      intro w
      calc
        _ = a * ⟪regularEnergyAnnularRiesz D u v, w⟫_ℝ := by
          simp only [regularEnergyAnnularRiesz_inner, map_smul, smul_apply, smul_eq_mul]
          ring
        _ = _ := (real_inner_smul_left (regularEnergyAnnularRiesz D u v) w a).symm)
    (by
      intro u v v'
      rw [← map_add C]
      apply congrArg C
      apply ext_inner_right ℝ
      intro w
      simp only [inner_add_left, regularEnergyAnnularRiesz_inner, map_add, add_apply, mul_add])
    (by
      intro a u v
      rw [← map_smul C]
      apply congrArg C
      apply ext_inner_right ℝ
      intro w
      calc
        _ = a * ⟪regularEnergyAnnularRiesz D u v, w⟫_ℝ := by
          simp only [regularEnergyAnnularRiesz_inner, map_smul, smul_apply, smul_eq_mul]
          ring
        _ = _ := (real_inner_smul_left (regularEnergyAnnularRiesz D u v) w a).symm)
  exact T.mkContinuous₂ _ (annularCorrection_le S D hH hL x m)

private theorem annularCorrection_norm_le (S : Stage s j) {lo hi H L : ℝ}
    (D : RegularEnergyAnnularCubic units lo hi) (hH : 1 ≤ H) (hL : L ∈ Icc H⁻¹ H)
    (x : Space3) (m : ℕ) :
    ‖annularCorrection S D hH hL x m‖ ≤
      taperedPhaseRate H m * s.band j ^ (m + 1) * (3 / units.hbar * ‖D.form‖) := by
  have hK : 0 ≤ taperedPhaseRate H m * s.band j ^ (m + 1) :=
    mul_nonneg (taperedPhaseRate_nonneg H m (zero_le_one.trans hH)) (pow_nonneg (zero_le_one.trans (band_ge_one s j)) _)
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity [units.quantum])
  intro u
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity [units.quantum])
  intro v
  exact annularCorrection_le S D hH hL x m u v

private theorem prepared_coordinate_eq (S : Stage s j) {lo hi H L : ℝ}
    (D : RegularEnergyAnnularCubic units lo hi) (hH : 1 ≤ H) (hL : L ∈ Icc H⁻¹ H)
    (x : Space3) (m : ℕ) (p : Coeff S) :
    coordinates m (DS.translate x (dilatedEnergy L
      (regularEnergyInverseShearPrepare S (regularEnergyAnnularInverse D) (amplitude S p)))) =
        coefficientTaper S hH hL x m p - annularCorrection S D hH hL x m (coefficientShift S p)
          (coefficientShift S p) := by
  let T := taperedDilatedEnergy S L
  let u := amplitude S p
  let v := regularEnergyAnnularShift D u
  have hu := (taperedDilatedEnergy_xNorm_le S (compactScale_pos hH hL) m (amplitude_valid S p)).1
  have hv := (taperedDilatedEnergy_xNorm_le S (compactScale_pos hH hL) m
    (regularEnergyAnnularShift_valid D u)).1
  have hL₀ : 0 < L := compactScale_pos hH hL
  change coordinates m (DS.translate x (T (u - v))) =
    translateMap x (coordinates m (T u)) -
      translateMap x (coordinates m (T (configuration (regularEnergyAnnularRiesz D (shift u) (shift u)))))
  rw [map_sub T, ← translateMap_coordinates x (x_sub hu hv), coordinates_sub hu hv, map_sub]
  congr 1
  exact congrArg (translateMap x) (tangent_coordinates_congr m
    (taperedDilatedEnergy_congr S hL₀ (regularEnergyAnnularShift_rep D u)))

private theorem linear_iteratedFDeriv_high_zero {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : E →L[ℝ] F) (p : E) {n : ℕ} (hn : 2 ≤ n) :
    ‖iteratedFDeriv ℝ n T p‖ = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [show 2 + k = (k + 1) + 1 by omega, ← norm_iteratedFDeriv_fderiv]
  rw [show fderiv ℝ (⇑T) = fun _ => T from funext fun _ => T.fderiv,
    iteratedFDeriv_const_of_ne (by omega : k + 1 ≠ 0), Pi.zero_apply]
  exact norm_zero (E := ContinuousMultilinearMap ℝ (fun _ : Fin (k + 1) => E) (E →L[ℝ] F))

/-- The common derivative base contributes bandwidth power `m + 1`.
The annular form, coefficient rank, and uniform physical amplitude cap enter
as separate factors, and the price is independent of the recentering. -/
def regularEnergyInverseShearCoordinatePrice (S : Stage s j) {lo hi : ℝ}
    (D : RegularEnergyAnnularCubic units lo hi) (m : ℕ) (R : ℝ) (H : ℝ := 4) : ℝ :=
  let d : ℝ := S.modes.d
  let Q := 2 * max d R
  (1 + taperedPhaseRate H m * d +
    4 * (taperedPhaseRate H m * (3 / units.hbar * ‖D.form‖)) * Q ^ 2) * s.band j ^ (m + 1)

/-- At any projected label in the physical amplitude cap, the exact
inverse-sheared, tapered, actively dilated, and recentered full energy
coordinates have ambient derivative norm at most the stage price to
the power of their order. The fixed subtraction is the entrance coordinate. -/
theorem regularEnergyAnnularInverse_coeff_jet_bound_on_compact_scales (S : Stage s j) {lo hi H L : ℝ}
    (D : RegularEnergyAnnularCubic units lo hi) (hH : 1 ≤ H) (hL : L ∈ Icc H⁻¹ H)
    (x : Space3) (m : ℕ) (centre : Phase) {R : ℝ} {p : Coeff S}
    (hp : normAmp (amplitude S p) ≤ R) :
    let B := regularEnergyInverseShearCoordinatePrice S D m R H
    let η (q : Coeff S) := coordinates m (DS.translate x (dilatedEnergy L
      (regularEnergyInverseShearPrepare S (regularEnergyAnnularInverse D) (amplitude S q)))) - centre
    1 ≤ B ∧ (∀ n, 1 ≤ n → ‖iteratedFDeriv ℝ n η p‖ ≤ B ^ n) ∧
      ∀ n, 3 ≤ n → iteratedFDeriv ℝ n η p = 0 := by
  intro B η
  let d : ℝ := S.modes.d
  let C := taperedPhaseRate H m
  let K := C * s.band j ^ (m + 1)
  let a := 3 / units.hbar * ‖D.form‖
  let Q := 2 * max d R
  let T := coefficientTaper S hH hL x m
  let V := coefficientShift S
  let W := annularCorrection S D hH hL x m
  let f (q : Coeff S) := W (V q) (V q)
  have hd : 0 ≤ d := Nat.cast_nonneg _
  have hC : 0 ≤ C := taperedPhaseRate_nonneg H m (zero_le_one.trans hH)
  have hBand : 1 ≤ s.band j ^ (m + 1) := one_le_pow₀ (band_ge_one s j)
  have hK : 0 ≤ K := mul_nonneg hC (zero_le_one.trans hBand)
  have ha : 0 ≤ a := mul_nonneg (div_nonneg (by norm_num) units.quantum.le) (norm_nonneg _)
  have hQ : 0 ≤ Q := mul_nonneg (by norm_num) (hd.trans (le_max_left _ _))
  have hT : ‖T‖ ≤ K * d := coefficientTaper_norm_le S hH hL x m
  have hV : ‖V‖ ≤ 2 * d := coefficientShift_norm_le S
  have hW : ‖W‖ ≤ K * a := annularCorrection_norm_le S D hH hL x m
  have hPrice : B = (1 + C * d + 4 * (C * a) * Q ^ 2) * s.band j ^ (m + 1) := rfl
  have hB : 1 ≤ B := by
    rw [hPrice]
    have hOne : 1 ≤ 1 + C * d + 4 * (C * a) * Q ^ 2 := by
      linarith only [mul_nonneg hC hd,
        mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (mul_nonneg hC ha)) (sq_nonneg Q)]
    exact one_le_mul_of_one_le_of_one_le hOne hBand
  have hBsum : K * d + 4 * (K * a) * Q ^ 2 ≤ B := by
    rw [hPrice]
    calc
      _ = (C * d + 4 * (C * a) * Q ^ 2) * s.band j ^ (m + 1) := by dsimp [K]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (zero_le_one.trans hBand)
  have hf : ContDiff ℝ ∞ f := (W.contDiff.comp V.contDiff).clm_apply V.contDiff
  have hη : η = (⇑T - f) - fun _ => centre := by
    funext q
    change coordinates m (DS.translate x (dilatedEnergy L
      (regularEnergyInverseShearPrepare S (regularEnergyAnnularInverse D) (amplitude S q)))) -
        centre = T q - f q - centre
    rw [prepared_coordinate_eq S D hH hL x m q]
  have hFirst (n : ℕ) (hn : 1 ≤ n) :
      iteratedFDeriv ℝ n η p = iteratedFDeriv ℝ n T p - iteratedFDeriv ℝ n f p := by
    have hSmooth : ContDiffAt ℝ n (⇑T - f) p :=
      ((T.contDiff (n := n)).sub (hf.of_le (by simp))).contDiffAt
    rw [hη, iteratedFDeriv_sub_apply hSmooth contDiffAt_const,
      iteratedFDeriv_const_of_ne (by omega : n ≠ 0), Pi.zero_apply, sub_zero,
      iteratedFDeriv_sub_apply T.contDiff.contDiffAt ((hf.of_le (by simp)).contDiffAt)]
  have hLinear (n : ℕ) (hn : 1 ≤ n) : ‖iteratedFDeriv ℝ n T p‖ ≤ K * d := by
    rcases eq_or_lt_of_le hn with h | h
    · rw [← h, norm_iteratedFDeriv_one, T.fderiv]
      exact hT
    · rw [linear_iteratedFDeriv_high_zero T p (by omega)]
      exact mul_nonneg hK hd
  have hShift (n : ℕ) : ‖iteratedFDeriv ℝ n V p‖ ≤ Q := by
    match n with
    | 0 =>
      rw [norm_iteratedFDeriv_zero]
      exact (shift_bound (amplitude_valid S p)).trans
        (mul_le_mul_of_nonneg_left (hp.trans (le_max_right _ _)) (by norm_num))
    | 1 =>
      rw [norm_iteratedFDeriv_one, V.fderiv]
      exact hV.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num))
    | n + 2 => rw [linear_iteratedFDeriv_high_zero V p (by omega)]; exact hQ
  have hQuadratic (n : ℕ) : ‖iteratedFDeriv ℝ n f p‖ ≤ ‖W‖ *
      ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
        ‖iteratedFDeriv ℝ i V p‖ * ‖iteratedFDeriv ℝ (n - i) V p‖ :=
    W.norm_iteratedFDeriv_le_of_bilinear V.contDiff V.contDiff p (by simp : (n : ℕ∞ω) ≤ ∞)
  have hHigh (n : ℕ) (hn : 3 ≤ n) : ‖iteratedFDeriv ℝ n f p‖ = 0 := by
    have hz : (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
        ‖iteratedFDeriv ℝ i V p‖ * ‖iteratedFDeriv ℝ (n - i) V p‖) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      by_cases hi : 2 ≤ i
      · simp [linear_iteratedFDeriv_high_zero V p hi]
      · simp [linear_iteratedFDeriv_high_zero V p (show 2 ≤ n - i by omega)]
    have h := hQuadratic n
    rw [hz, mul_zero] at h
    exact le_antisymm h (norm_nonneg _)
  have hLow (n : ℕ) (hn : n ≤ 2) : ‖iteratedFDeriv ℝ n f p‖ ≤ 4 * (K * a) * Q ^ 2 := by
    refine (hQuadratic n).trans ?_
    have hSum : (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ)) = (2 : ℝ) ^ n := by
      exact_mod_cast Nat.sum_range_choose n
    calc
      _ ≤ ‖W‖ * ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * Q ^ 2 := by
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        apply Finset.sum_le_sum
        intro i _
        rw [mul_assoc, pow_two]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul (hShift i) (hShift (n - i)) (norm_nonneg _) hQ) (Nat.cast_nonneg _)
      _ = ‖W‖ * (2 ^ n * Q ^ 2) := by rw [← Finset.sum_mul, hSum]
      _ ≤ _ := by
        have hPow : (2 : ℝ) ^ n ≤ 4 := (pow_le_pow_right₀ (by norm_num) hn).trans_eq (by norm_num)
        calc
          _ ≤ (K * a) * (4 * Q ^ 2) := mul_le_mul hW
            (mul_le_mul_of_nonneg_right hPow (sq_nonneg _)) (by positivity) (mul_nonneg hK ha)
          _ = _ := by ring
  have hZero (n : ℕ) (hn : 3 ≤ n) : iteratedFDeriv ℝ n η p = 0 := by
    rw [hFirst n (by omega), norm_eq_zero.mp (linear_iteratedFDeriv_high_zero T p (by omega)),
      norm_eq_zero.mp (hHigh n hn), sub_zero]
  refine ⟨hB, fun n hn => ?_, hZero⟩
  by_cases h : n ≤ 2
  · rw [hFirst n hn]
    exact (norm_sub_le _ _).trans (((add_le_add (hLinear n hn) (hLow n h)).trans hBsum).trans
      (by simpa only [pow_one] using pow_le_pow_right₀ hB hn))
  · rw [hZero n (by omega), norm_zero]
    exact pow_nonneg (zero_le_one.trans hB) _

theorem regularEnergyAnnularInverse_coeff_jet_bound (S : Stage s j) {lo hi L : ℝ}
    (D : RegularEnergyAnnularCubic units lo hi) (hL : L ∈ Icc (1 / 4 : ℝ) 4)
    (x : Space3) (m : ℕ) (centre : Phase) {R : ℝ} {p : Coeff S}
    (hp : normAmp (amplitude S p) ≤ R) :
    let B := regularEnergyInverseShearCoordinatePrice S D m R
    let η (q : Coeff S) := coordinates m (DS.translate x (dilatedEnergy L
      (regularEnergyInverseShearPrepare S (regularEnergyAnnularInverse D) (amplitude S q)))) - centre
    1 ≤ B ∧ (∀ n, 1 ≤ n → ‖iteratedFDeriv ℝ n η p‖ ≤ B ^ n) ∧
      ∀ n, 3 ≤ n → iteratedFDeriv ℝ n η p = 0 := by
  exact regularEnergyAnnularInverse_coeff_jet_bound_on_compact_scales S D (H := 4) (by norm_num)
    (by simpa only [one_div] using hL) x m centre hp

end QG.Scalar.Fields
