import QG.Scalar.Scattering.Collision.Generators.OrdinaryConservation
import QG.Scalar.Scattering.Collision.Generators.OrdinarySpectatorBound
import QG.Scalar.Scattering.Radial.OccupationPacketNorm
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! Cartesian marginals with the exact Fourier and Jacobian normalization. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal
namespace QG.Scalar.Scattering
open ScalarModel

private def spectralNormalization : ℝ≥0∞ := ENNReal.ofReal ((2 * Real.pi)^4)

private theorem conservingNormalization_mul_spectralNormalization :
    conservingNormalization * spectralNormalization = 1 := by
  rw [conservingNormalization, spectralNormalization, ← ENNReal.ofReal_mul (by positivity),
    inv_mul_cancel₀ (by positivity), ENNReal.ofReal_one]

private theorem lintegral_occupationSpectralMeasure_cartesian (c : Constants) (n : ℕ)
    {F : Shell (2+n) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ p, ENNReal.ofReal (jac c p ^ 2) * F (c.hbar⁻¹ • p) ∂occupationSpectralMeasure n) =
      spectralNormalization * ∫⁻ k, F k := by
  have hμ : occupationSpectralMeasure n = spectralNormalization • occupationPacketMeasure n := by
    unfold occupationSpectralMeasure occupationPacketMeasure spectralNormalization
    have hW : Measurable (fun p : Shell (2+n) => ENNReal.ofReal (onShell p)) := by
      unfold onShell legMeasure
      fun_prop
    rw [← withDensity_smul _ hW]
    congr 1
    ext p
    simp only [Pi.smul_apply, smul_eq_mul, ENNReal.ofReal_mul (by positivity : 0 ≤ (2 * Real.pi)^4)]
  rw [hμ, lintegral_smul_measure, smul_eq_mul, lintegral_occupationPacketMeasure_cartesian c n hF]

/-- A fibre row bound transports to Cartesian volume with its original
constant. The inverse Fourier factor cancels the shell normalization. -/
theorem ordinary_cartesian_left_of_fibre_row {c : Constants} {x : Realized c} (p : Packets x)
    (a b : ℕ) {W : Shell (2+a) × Shell (2+b) → ℝ≥0∞} (hW : Measurable W)
    {B : ℝ≥0∞} (hB : B ≠ ⊤)
    (hrow : ∀ u : Shell (2+a), total u ∈ futureCone →
      (∫⁻ v, W (u, v) ∂occupationFibreMeasure b (total u)) ≤ B) :
    ((p.measure (2+a) (2+b)).withDensity (fun z => W z * ENNReal.ofReal (jac c z.1 ^ 2))).map
      (fun z => c.hbar⁻¹ • z.1) ≤ B • volume := by
  let L (z : Shell (2+a) × Shell (2+b)) := c.hbar⁻¹ • z.1
  have hL : Measurable L := (measurable_const_smul c.hbar⁻¹).comp measurable_fst
  have hJ : Measurable (fun z : Shell (2+a) × Shell (2+b) => ENNReal.ofReal (jac c z.1 ^ 2)) := by
    unfold jac
    fun_prop
  have hWS : Measurable (fun z : Shell (2+a) × Shell (2+b) =>
      W z * ENNReal.ofReal (jac c z.1 ^ 2)) := hW.mul hJ
  have htest (S : Set (Shell (2+a))) (hS : MeasurableSet S) :
      Measurable (fun z => W z * ENNReal.ofReal (jac c z.1 ^ 2) * (L ⁻¹' S).indicator 1 z) :=
    hWS.mul (measurable_one.indicator (hL hS))
  refine Measure.le_iff.mpr fun S hS => ?_
  rw [Measure.map_apply hL hS, ← lintegral_indicator_one (hL hS),
    lintegral_withDensity_eq_lintegral_mul _ hWS (measurable_one.indicator (hL hS))]
  simp only [Pi.mul_apply]
  rw [lintegral_packets_measure_incoming p a b (htest S hS)]
  let F : Shell (2+a) → ℝ≥0∞ := S.indicator 1
  have hF : Measurable F := measurable_one.indicator hS
  let J (u : Shell (2+a)) := ENNReal.ofReal (jac c u ^ 2) * F (c.hbar⁻¹ • u)
  have hP : ∀ᵐ u : Shell (2+a) ∂occupationSpectralMeasure a, total u ∈ futureCone := by
    exact (withDensity_absolutelyContinuous _ _).ae_le
      ((ae_shell_massShell c (by omega : 2 ≤ 2+a)).mono fun u hu => future_total_of_massShell hu)
  have hrow' (u : Shell (2+a)) :
      (∫⁻ v, (W (u, v) * ENNReal.ofReal (jac c u ^ 2)) *
          (L ⁻¹' S).indicator 1 (u, v) ∂occupationFibreMeasure b (total u)) =
        J u * ∫⁻ v, W (u, v) ∂occupationFibreMeasure b (total u) := by
    have hf (v : Shell (2+b)) : (L ⁻¹' S).indicator 1 (u, v) = F (c.hbar⁻¹ • u) := by
      by_cases h : c.hbar⁻¹ • u ∈ S
      · simp [F, L, h]
      · simp [F, L, h]
    have hfin : J u ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by
      by_cases h : c.hbar⁻¹ • u ∈ S <;> simp [F, h])
    simp_rw [hf, show ∀ v : Shell (2+b), W (u, v) * ENNReal.ofReal (jac c u^2) * F (c.hbar⁻¹ • u) =
      J u * W (u, v) from fun _ => by unfold J; ac_rfl, lintegral_const_mul' _ _ hfin]
  simp_rw [hrow']
  calc
    _ ≤ conservingNormalization * ∫⁻ u, B * J u ∂occupationSpectralMeasure a := by
      apply mul_le_mul_of_nonneg_left _ zero_le
      apply lintegral_mono_ae
      filter_upwards [hP] with u hu
      rw [mul_comm B]
      exact mul_le_mul_of_nonneg_left (hrow u hu) zero_le
    _ = B • (volume : Measure (Shell (2+a))) S := by
      rw [lintegral_const_mul' B _ hB]
      have h := lintegral_occupationSpectralMeasure_cartesian c a hF
      change (∫⁻ u, J u ∂occupationSpectralMeasure a) = _ at h
      rw [h, lintegral_indicator_one hS, smul_eq_mul]
      calc
        _ = B * (conservingNormalization * spectralNormalization) * volume S := by ac_rfl
        _ = _ := by rw [conservingNormalization_mul_spectralNormalization, mul_one]

theorem ordinary_cartesian_right_of_fibre_column {c : Constants} {x : Realized c} (p : Packets x)
    (a b : ℕ) {W : Shell (2+a) × Shell (2+b) → ℝ≥0∞} (hW : Measurable W)
    {B : ℝ≥0∞} (hB : B ≠ ⊤)
    (hrow : ∀ v : Shell (2+b), total v ∈ futureCone →
      (∫⁻ u, W (u, v) ∂occupationFibreMeasure a (total v)) ≤ B) :
    ((p.measure (2+a) (2+b)).withDensity (fun z => W z * ENNReal.ofReal (jac c z.2 ^ 2))).map
      (fun z => c.hbar⁻¹ • z.2) ≤ B • volume := by
  have he := conservation_swap_preserving (p.coarea (2+a) (2+b) (by omega) (by omega))
    (p.coarea (2+b) (2+a) (by omega) (by omega))
  let R (z : Shell (2+a) × Shell (2+b)) := c.hbar⁻¹ • z.2
  have hR : Measurable R := (measurable_const_smul c.hbar⁻¹).comp measurable_snd
  let J (z : Shell (2+a) × Shell (2+b)) := W z * ENNReal.ofReal (jac c z.2 ^ 2)
  have hJ : Measurable J := hW.mul (by unfold jac; fun_prop)
  have hcomp : ((p.measure (2+b) (2+a)).withDensity (J ∘ Prod.swap)).map Prod.swap =
      (p.measure (2+a) (2+b)).withDensity J := by
    apply Measure.ext_of_lintegral
    intro F hF
    rw [lintegral_map hF measurable_swap]
    change (∫⁻ z, (F ∘ Prod.swap) z ∂(p.measure (2+b) (2+a)).withDensity (J ∘ Prod.swap)) = _
    rw [lintegral_withDensity_eq_lintegral_mul _ (hJ.comp measurable_swap) (hF.comp measurable_swap),
      lintegral_withDensity_eq_lintegral_mul _ hJ hF]
    exact he.lintegral_comp (hJ.mul hF)
  have h := ordinary_cartesian_left_of_fibre_row p b a (hW.comp measurable_swap) hB hrow
  change ((p.measure (2+b) (2+a)).withDensity (J ∘ Prod.swap)).map (R ∘ Prod.swap) ≤ B • volume at h
  rw [← Measure.map_map hR measurable_swap, hcomp] at h
  exact h

end QG.Scalar.Scattering
