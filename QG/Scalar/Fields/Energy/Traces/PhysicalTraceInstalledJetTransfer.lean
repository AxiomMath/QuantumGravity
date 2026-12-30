import QG.Scalar.Fields.Energy.Traces.PhysicalTraceInstalledJetCoordinates
import QG.Scalar.Fields.Energy.Traces.PhysicalTraceIntegratedJetError
import QG.Scalar.Fields.Energy.Traces.PhysicalTraceHighEnergyRead

/-! Transfer the translated complementary-mesh error to the full physical label. -/

noncomputable section
open Filter MeasureTheory Set Metric ContinuousLinearMap
open scoped ContDiff Topology ENNReal

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Canonical.BH QG.Canonical.BH.FractionSymbol QG.Scalar.Geometry
  NativeAperture NativeMeshInputSymbol NativeAntiWickCoherent
open ScalarModel.BH (Schedule units r)
open Dirichlet (xNorm_zero_eq_normAmp)
open private physicalTrace_toEnergy_sub from QG.Scalar.Fields.Energy.Traces.PhysicalTraceMeshComplementFitted
open private nativeCollar_weighted_amplitude from QG.Scalar.Fields.Energy.Traces.RegularEnergyNativeCollarEnergy
open private translated_rep_energy_valid from QG.Scalar.Fields.Energy.Traces.PhysicalTraceInstalledJetCoordinates
open private amplitude_congr from QG.Scalar.Geometry.Spacetime.Restart

set_option maxHeartbeats 5500000
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

variable {s : Schedule} {j : ℕ}

/-- The norm of the complementary translated energy coordinate is the
physical Fourier-energy norm of the installed high-band complement. -/
theorem physicalTrace_installed_complement_norm (S₀ : Stage s j) (hb : 2 ≤ s.band j)
    (z : SignedFreeNativeEnergy (s.band j)) (u : Amp) (y : Space3)
    (hHigh : signedFreeNativeEnergyRep z =ᵐ[volume] registeredTrace_highBand (s.band j) u) :
    ‖(physicalTrace_translateNativeEnergy (s.band j) y - physicalTrace_installedMeshEnergy S₀ hb y) z‖ =
      xNorm 0 (toEnergy units (registeredTrace_highBand (s.band j) (DS.translate y u) -
        nativeRadialPhysicalProject s j (DS.translate y u))) := by
  let S := nativeRadialScalarStage S₀
  let f := DS.translate y u
  let v := DS.translate y (signedFreeNativeEnergyRep z)
  let w := registeredTrace_highBand (s.band j) f
  have hBand : v =ᵐ[volume] w := by
    filter_upwards [hHigh] with k hk
    by_cases h : ‖k‖ ≤ (s.band j) ^ 2 <;> simp [v, w, f, DS.translate, registeredTrace_highBand, hk, h]
  have hEnergy : toEnergy units v =ᵐ[volume] toEnergy units w := by
    filter_upwards [hBand] with k hk
    simp only [toEnergy, weightedAmp, hk]
  have hV : Amplitude (toEnergy units v) := translated_rep_energy_valid y z
  have hW : Amplitude (toEnergy units w) := (amplitude_congr hEnergy).mp hV
  have hProjLabel : nativeCollarProjectedLabel S v = nativeCollarProjectedLabel S f :=
    (physicalTrace_translate_projected_congr S y hHigh).trans
      (registeredTrace_highBand_projectedLabel S rfl hb u y)
  have hProj : nativeRadialPhysicalProject s j v = nativeRadialPhysicalProject s j f := by
    rw [← nativeRadialScalarStage_project S₀]
    have hRead (g : Amp) : S.project g = amplitude S (nativeCollarDecode S (nativeCollarProjectedLabel S g)) := by
      rw [show nativeCollarDecode S (nativeCollarProjectedLabel S g) =
        projectCoefficients S (label S.modes g) from (nativeCollarEnergyCoordinates S).symm_apply_apply _]
      rfl
    change S.project v = S.project f
    rw [hRead v, hRead f, hProjLabel]
  have hP : Amplitude (toEnergy units (nativeRadialPhysicalProject s j f)) := by
    rw [← nativeRadialScalarStage_project S₀]
    exact nativeCollar_weighted_amplitude S (projectCoefficients S (label S.modes f))
  change ‖(physicalTrace_translateNativeEnergy (s.band j) y z : RealFrameAmbient) -
    (physicalTrace_installedMeshEnergy S₀ hb y z : RealFrameAmbient)‖ = _
  rw [physicalTrace_translateNativeEnergy_read, physicalTrace_installedMeshEnergy_read]
  change ‖ampLp (toEnergy units v) - ampLp (toEnergy units (nativeRadialPhysicalProject s j v))‖ = _
  rw [ampLp_congr hV hW hEnergy, hProj, ← ampLp_sub hW hP,
    ampLp_norm (amplitude_sub hW hP), xNorm_zero_eq_normAmp, physicalTrace_toEnergy_sub]

/-- Quantitative transfer across the actual outer mesh edge `2b` and the
active band edge `b²`, with the weighted tail on its original spectrum. -/
theorem physicalTrace_installed_complement_two_edges (S₀ : Stage s j) (hb : 2 ≤ s.band j)
    (z : SignedFreeNativeEnergy (s.band j)) (u : Amp) (y : Space3) (q : ℕ)
    (hHigh : signedFreeNativeEnergyRep z =ᵐ[volume] registeredTrace_highBand (s.band j) u)
    (hAmp : Amplitude (DS.translate y u)) (hX : X q (toEnergy units (DS.translate y u))) :
    ‖(physicalTrace_translateNativeEnergy (s.band j) y - physicalTrace_installedMeshEnergy S₀ hb y) z‖ ≤
      (2 * Real.sqrt units.hbar * s.band j) *
        normAmp (nativeRadialPhysicalProject s j (DS.translate y u) - DS.translate y u) +
      (2 * s.band j)⁻¹ ^ q * xNorm q (toEnergy units (DS.translate y u)) := by
  rw [physicalTrace_installed_complement_norm S₀ hb z u y hHigh]
  obtain ⟨hVal, hPrice⟩ := nativeRadialPhysicalProject_reference_energy_le s j 0 q hAmp
    (by simpa only [Nat.zero_add] using hX)
  exact (physicalTrace_native_complement_le s j 0 (DS.translate y u) hb hVal).2.trans
    (by simpa only [pow_zero, one_mul, Nat.zero_add, pow_one] using hPrice)

/-- Install the fixed-order physical complementary tail on the same
translated compact reference family, before the integrated error estimate. -/
theorem physicalTrace_installed_reference_complement {P : ScalarModel.BH.Shape} {δ J : ℝ}
    {g : ScalarModel.BH.Geometry P δ} (A : QG.Canonical.BH.Continuation g J)
    {I : Set ℝ} (hI : IsCompact I) {L : ℝ} (hL : 1 ≤ L) (q : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ s : Schedule, ∀ᶠ j in atTop, ∀ t ∈ I, ∀ R : ℝ,
      R / r j ∈ Icc L⁻¹ L → ∀ y : Space3, ‖y‖ ≤ s.band j →
      ∀ (S₀ : Stage s j) (hb : 2 ≤ s.band j) (z : SignedFreeNativeEnergy (s.band j)),
        signedFreeNativeEnergyRep z =ᵐ[volume] registeredTrace_highBand (s.band j) (native R j (A.y t)) →
        ‖(physicalTrace_translateNativeEnergy (s.band j) y - physicalTrace_installedMeshEnergy S₀ hb y) z‖ ≤
          C / s.band j ^ q := by
  obtain ⟨C, hC, hRef⟩ := physicalTrace_compact_native_complement_all_orders A hI hL 0 q
  refine ⟨C, hC, fun s => ?_⟩
  filter_upwards [hRef s] with j hj t ht R hRatio y hy S₀ hb z hz
  exact (physicalTrace_installed_complement_norm S₀ hb z (native R j (A.y t)) y hz).trans_le
    (hj t ht R hRatio y hy).2

/-- Use the same finite Lebesgue volume as the active translates. The
outside germ gives equality with the full-space error at the base point. -/
theorem physicalTrace_installed_integrated_jet_error (S₀ : Stage s j) (hb : 2 ≤ s.band j)
    (U : SignedFreeNativeEnergy (s.band j) → ℝ) (hU : ContDiff ℝ 2 U)
    (A : SignedFreeNativeEnergy (s.band j) → Space3 → ℝ)
    (A' : SignedFreeNativeEnergy (s.band j) → Space3 → SignedFreeNativeEnergy (s.band j) →L[ℝ] ℝ)
    (hcA : ∀ w, Continuous (A w)) (hcA' : ∀ w, Continuous (A' w))
    (hA : ∀ y w, HasFDerivAt (fun v => A v y) (A' w y) w)
    (z : SignedFreeNativeEnergy (s.band j)) (u : Amp)
    (hHigh : signedFreeNativeEnergyRep z =ᵐ[volume] registeredTrace_highBand (s.band j) u)
    {ρ C₁ C₂ B₀ B₁ ε : ℝ} (hρ : 0 < ρ)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (h₁ : ∀ w : SignedFreeNativeEnergy (s.band j), ‖fderiv ℝ U w‖ ≤ C₁)
    (h₂ : ∀ w : SignedFreeNativeEnergy (s.band j), ‖iteratedFDeriv ℝ 2 U w‖ ≤ C₂)
    (hB₀ : 0 ≤ B₀) (hB₁ : 0 ≤ B₁)
    (hExterior₀ : ∀ w ∈ ball z ρ, ∀ y, ‖A w y‖ ≤ B₀)
    (hExterior₁ : ∀ w ∈ ball z ρ, ∀ y, ‖A' w y‖ ≤ B₁) :
    let K := closedBall (0 : Space3) (s.band j)
    let P := physicalTrace_installedMeshEnergy S₀ hb
    let H := physicalTrace_translateNativeEnergy (s.band j)
    let I (w : SignedFreeNativeEnergy (s.band j)) (y : Space3) :=
      A w y * (regularEnergyCorrectionLocalJet U (P y) (H y) w - U (H y w))
    (∀ w ∈ ball z ρ, ∀ y ∉ K, I w y = 0) →
    (∀ y ∈ K, xNorm 0 (toEnergy units (registeredTrace_highBand (s.band j) (DS.translate y u) -
      nativeRadialPhysicalProject s j (DS.translate y u))) ≤ ε) →
    let D (w : SignedFreeNativeEnergy (s.band j)) := ∫ y, I w y
    DifferentiableAt ℝ D z ∧
      ‖D z‖ ≤ volume.real K * (B₀ * (2 * C₁) * ε) ∧
      ‖fderiv ℝ D z‖ ≤ volume.real K * ((2 * C₁ * B₁ + B₀ * (C₂ * 3)) * ε) := by
  intro K P H I hOutside hTail D
  let μ := volume.restrict K
  have hK : IsCompact K := isCompact_closedBall _ _
  let hFinite : IsFiniteMeasure μ := ⟨by simpa [μ] using hK.measure_lt_top (μ := volume)⟩
  have hComp : ∀ᵐ y ∂μ, ‖(H y - P y) z‖ ≤ ε := by
    filter_upwards [ae_restrict_mem (μ := volume) (s := K) hK.measurableSet] with y hy
    exact (physicalTrace_installed_complement_norm S₀ hb z u y hHigh).trans_le (hTail y hy)
  have hBound (y : Space3) : ‖H y‖ + ‖P y‖ ≤ 3 :=
    (add_le_add (physicalTrace_translateNativeEnergy_norm _ y)
      (physicalTrace_installedMeshEnergy_norm S₀ hb y)).trans_eq (by norm_num)
  obtain ⟨hd, hv, hder⟩ := physicalTrace_integrated_correction_error (μ := μ) U hU P H
    (physicalTrace_installedMeshEnergy_continuous S₀ hb) (physicalTrace_translateNativeEnergy_continuous _)
    A A' hcA hcA' hA z hρ (by norm_num) hBound hC₁ hC₂ h₁ (fun w => by
      simpa only [← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one] using h₂ w)
    hB₀ hB₁ hExterior₀ hExterior₁ hComp
  let D₀ (w : SignedFreeNativeEnergy (s.band j)) := ∫ y, I w y ∂μ
  have he : D =ᶠ[𝓝 z] D₀ := by
    filter_upwards [ball_mem_nhds z hρ] with w hw
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero (hOutside w hw)).symm
  have hMeasure : (μ univ).toReal = volume.real K := by simp [μ, Measure.real]
  exact ⟨(hd.hasFDerivAt.congr_of_eventuallyEq he).differentiableAt,
    he.eq_of_nhds.symm ▸ (hMeasure ▸ hv), (he.fderiv_eq (𝕜 := ℝ)).symm ▸ (hMeasure ▸ hder)⟩

/-- Convert the deterministic energy derivative estimate to the entire
physical amplitude label, using only the actual upper edge of `P⁺`. -/
theorem physicalTrace_installed_label_derivative (D : SignedFreeNativeEnergy (s.band j) → ℝ)
    (x : screenSpace) (hD : DifferentiableAt ℝ D (signedFreeNativeHighEnergy (s.band j) x))
    {C : ℝ} (hC : 0 ≤ C) (h : ‖fderiv ℝ D (signedFreeNativeHighEnergy (s.band j) x)‖ ≤ C) :
    ‖fderiv ℝ (D ∘ signedFreeNativeHighEnergy (s.band j)) x‖ ≤ C * |s.band j| := by
  rw [(hD.hasFDerivAt.comp x (signedFreeNativeHighEnergy (s.band j)).hasFDerivAt).fderiv]
  exact (opNorm_comp_le _ _).trans (mul_le_mul h (signedFreeNativeHighEnergy_norm _)
    (norm_nonneg _) hC)

end QG.Scalar.Fields
