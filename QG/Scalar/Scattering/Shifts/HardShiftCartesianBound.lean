import QG.Scalar.Scattering.Shifts.HardShiftCartesian

/-! The squared operator price of the marked hard shift in the
Cartesian normalization, uniform in the free time and the energy cut. -/

noncomputable section
open Filter MeasureTheory
open scoped ENNReal Topology Classical

namespace QG.Scalar.Scattering
open ScalarModel Canonical.HardShift

open private measurable_hardShiftCartesian from QG.Scalar.Scattering.Shifts.HardShiftCartesian
open private spectralNormalization from QG.Scalar.Scattering.Collision.Generators.OrdinaryCartesian

def hardShiftSectionPrice (c : Constants) (D : ℝ) : ℝ≥0∞ :=
  16 * (ENNReal.ofReal (|c.vertex|^2) * (hardShiftSchurConstant c * ENNReal.ofReal D))

theorem hardShiftSectionPrice_lt_top (c : Constants) (D : ℝ) : hardShiftSectionPrice c D < ⊤ :=
  ENNReal.mul_lt_top (by norm_num) (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.mul_lt_top (hardShiftSchurConstant_lt_top c) ENNReal.ofReal_lt_top))

theorem hardShiftFreeMarked_component_sq_le (c : Constants) {B D : ℝ} (hB : 0 < B)
    (hsmall : B ≤ c.mass / 2) (hD : 0 < D) (hDc : D ≤ c.mass) {u : Sector 2}
    (hu : ∀ j, Measurable (fun p => u p j)) (hs : ∀ p, SpinScreened p (u p))
    (a : Spins 3) (t : ℝ) :
    (∫⁻ k, ENNReal.ofReal (‖hardShiftFreeMarked c B D t u k a‖^2) ∂occupationSpectralMeasure 1) ≤
      hardShiftSectionPrice c D * ∫⁻ p, hardShiftSpinSquare u p ∂occupationSpectralMeasure 0 := by
  let F := hardShiftSpinSquare u
  have hF := measurable_hardShiftSpinSquare hu
  have hM (i : Fin 2) := measurable_hardShiftCutSquare c B D i hF
  let C := ENNReal.ofReal (|c.vertex|^2)
  let K := hardShiftSchurConstant c * ENNReal.ofReal D
  let Z := ∫⁻ p, F p ∂occupationSpectralMeasure 0
  calc
    _ ≤ ∫⁻ k, hardShiftMarkedMajorant c B D u k ∂occupationSpectralMeasure 1 :=
      lintegral_mono (fun k => hardShiftFreeMarked_sq_le c hB hsmall t hu hs k a)
    _ = (2 * C) * ∑ i : Fin 2, ∫⁻ k, hardShiftCutSquare c B D i F k ∂occupationSpectralMeasure 1 := by
      unfold hardShiftMarkedMajorant
      rw [lintegral_const_mul _ (Finset.measurable_sum _ fun i _ => hM i),
        lintegral_finsetSum _ (fun i _ => hM i)]
    _ ≤ (2 * C) * ∑ _i : Fin 2, ((4 * K) * Z) := by
      apply mul_le_mul_right
      exact Finset.sum_le_sum fun i _ => hardShiftCutSquare_bound c hB hsmall hD hDc i hF
    _ = _ := by
      change (2 * C) * (∑ _i : Fin 2, ((4 * K) * Z)) = (16 * (C * K)) * Z
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      norm_num only [Nat.cast_ofNat]
      calc
        _ = (2 * 2 * 4 : ℝ≥0∞) * (C * K) * Z := by ac_rfl
        _ = _ := by norm_num

theorem lintegral_hardShiftCartesian_spinSq (c : Constants) {u : Sector 2}
    (hu : ∀ j, Measurable (fun p => u p j)) :
    (∫⁻ p, hardShiftSpinSquare u p ∂occupationSpectralMeasure 0) =
      spectralNormalization * ∫⁻ k, ∑ i : Spins 2, ENNReal.ofReal (‖cartesian c u k i‖^2) := by
  have hCart (i : Spins 2) : Measurable (fun k => cartesian c u k i) := by
    apply (measurable_hardShiftCartesian c (hu i))
  simp_rw [hardShiftSpinSquare, ENNReal.ofReal_sum_of_nonneg (fun i _ => sq_nonneg ‖u _ i‖)]
  rw [lintegral_finsetSum _ (fun i _ => ((hu i).norm.pow_const 2).ennreal_ofReal),
    lintegral_finsetSum _ (fun i _ => ((hCart i).norm.pow_const 2).ennreal_ofReal)]
  simp only [lintegral_hardShiftCartesian_sq c 0 (hu _), Finset.mul_sum]

theorem hardShiftFreeMarked_cartesian_component_sq_le (c : Constants) {B D : ℝ} (hB : 0 < B)
    (hsmall : B ≤ c.mass / 2) (hD : 0 < D) (hDc : D ≤ c.mass) {u : Sector 2}
    (hu : ∀ j, Measurable (fun p => u p j)) (hs : ∀ p, SpinScreened p (u p))
    (a : Spins 3) (t : ℝ) :
    (∫⁻ k, ENNReal.ofReal (‖cartesian c (hardShiftFreeMarked c B D t u) k a‖^2)) ≤
      hardShiftSectionPrice c D *
        ∫⁻ k, ∑ i : Spins 2, ENNReal.ofReal (‖cartesian c u k i‖^2) := by
  have h := hardShiftFreeMarked_component_sq_le c hB hsmall hD hDc hu hs a t
  have hm := measurable_hardShiftFreeMarked c B D t hu a
  rw [lintegral_hardShiftCartesian_sq c 1 hm, lintegral_hardShiftCartesian_spinSq c hu] at h
  have hN : spectralNormalization ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (by positivity : 0 < (2 * Real.pi)^4)).ne'
  have hT : spectralNormalization ≠ ⊤ := ENNReal.ofReal_ne_top
  let X := ∫⁻ k, ENNReal.ofReal (‖cartesian c (hardShiftFreeMarked c B D t u) k a‖^2)
  let Y := ∫⁻ k, ∑ i : Spins 2, ENNReal.ofReal (‖cartesian c u k i‖^2)
  change spectralNormalization * X ≤ hardShiftSectionPrice c D * (spectralNormalization * Y) at h
  calc
    _ = spectralNormalization⁻¹ * (spectralNormalization * X) := by
      rw [← mul_assoc, ENNReal.inv_mul_cancel hN hT, one_mul]
    _ ≤ spectralNormalization⁻¹ * (hardShiftSectionPrice c D * (spectralNormalization * Y)) :=
      mul_le_mul_right h _
    _ = (spectralNormalization⁻¹ * spectralNormalization) * (hardShiftSectionPrice c D * Y) := by ac_rfl
    _ = _ := by rw [ENNReal.inv_mul_cancel hN hT, one_mul]

theorem hardShiftFreeMarked_cartesian_sq_tendsto (c : Constants) {B D : ℝ} (hB : 0 < B)
    (hsmall : B ≤ c.mass / 2) (hD : 0 < D) (hDc : D ≤ c.mass) {u : Sector 2}
    (hu : ∀ j, Measurable (fun p => u p j)) (hs : ∀ p, SpinScreened p (u p))
    (hfin : (∫⁻ p, hardShiftSpinSquare u p ∂occupationSpectralMeasure 0) < ⊤)
    (a : Spins 3) :
    Tendsto (fun t => ∫⁻ k, ENNReal.ofReal (‖cartesian c (hardShiftFreeMarked c B D t u) k a‖^2))
      (cocompact ℝ) (𝓝 0) := by
  have h := hardShiftFreeMarked_sq_tendsto c hB hsmall hD hDc hu hs hfin a
  simp_rw [lintegral_hardShiftCartesian_sq c 1 (measurable_hardShiftFreeMarked c B D _ hu a)] at h
  have hN : spectralNormalization ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (by positivity : 0 < (2 * Real.pi)^4)).ne'
  have hT : spectralNormalization ≠ ⊤ := ENNReal.ofReal_ne_top
  have hc : ContinuousAt (fun x : ℝ≥0∞ => spectralNormalization⁻¹ * x) 0 :=
    ENNReal.continuousAt_const_mul (Or.inl (ENNReal.inv_ne_top.mpr hN))
  have ht := hc.tendsto.comp h
  simpa only [Function.comp_def, ← mul_assoc, ENNReal.inv_mul_cancel hN hT, one_mul, mul_zero] using ht

end QG.Scalar.Scattering
