import QG.Scalar.Fields.Energy.Traces.PhysicalTraceNativeWhiteInstalledPrice
import QG.Scalar.Fields.Energy.Traces.PhysicalTraceEnergyRead
import QG.Scalar.Geometry.Radial.Mesh.RadialNativeStageAssembly

/-! Instantiate the translated white contraction with the installed scalar and TT mesh. -/

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ContDiff Topology

namespace QG.Scalar.Fields
set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 250000

open ScalarModel Boson QG.Canonical.BH.FractionSymbol QG.Scalar.Geometry
open ScalarModel.BH (Schedule units)
open private normAmp_scalar_part_le from QG.Scalar.Geometry.Radial.Mesh.RadialStagePlacement

variable {s : Schedule} {j : ℕ}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {ι : Type*} [Fintype ι]

/-- Both projected-label charts in the installed trace are supplied by the
same native mesh. Its deterministic chart uses the full energy norm, and
the literal exterior probes retain the scalar part of the same representative. -/
theorem physicalTrace_priced_nativeStage_cutoff (S₀ : Stage s j)
    (F : Amp → ℝ)
    (β : NativeCollarEnergySpace (nativeRadialScalarStage S₀) → ℝ)
    (hβ : ContDiff ℝ 4 β)
    (B : ℕ → ℝ) (hB : ∀ m ≤ 4, ∀ p, ‖iteratedFDeriv ℝ m β p‖ ≤ B m)
    (hInactive : ∀ p, nativeCollarPower (nativeRadialScalarStage S₀) p ≤ S₀.edge → β p = 0)
    (basis : OrthonormalBasis ι ℝ (NativeCollarEnergySpace (nativeRadialScalarStage S₀)))
    (rep : E → Amp) (hRep : ∀ z, Amplitude (rep z))
    (hEnergy : ∀ z, Amplitude (toEnergy units (rep z)))
    (hNorm : ∀ z, normAmp (toEnergy units (rep z)) ≤ ‖z‖)
    (hAdd : ∀ u v, rep (u + v) =ᵐ[volume] rep u + rep v)
    (hSmul : ∀ (r : ℝ) u, rep (r • u) =ᵐ[volume] (r : ℂ) • rep u)
    (U : E →L[ℝ] screenSpace →L[ℝ] screenSpace)
    (white : HilbertBasis ℕ ℝ screenSpace)
    (Pplus : E →L[ℝ] E) (χ : ℝ → ℝ) (e : E → ℝ)
    (hχ : ContDiff ℝ 2 χ) (he : ContDiff ℝ 2 e) :
    let S := nativeRadialScalarStage S₀
    let literal (w : screenSpace) := ∫ y : Space3,
      (regularEnergyProbePower S.probe (DS.translate y (frameRep w))) ^ 2 *
        regularEnergyLocalQuotient S.probe S.cutoff F (regularEnergyNativeFree S)
          (S.project (DS.translate y (frameRep w)))
    ∃ A : ((Fin S.count × Bool) × (Fin S.count × Bool)) →
        PhysicalTraceIndex ι → PhysicalTraceSummand (volume : Measure Space3) E screenSpace,
      let C (z : E) := ∑ i, ∑ k, (A i k).integral U z
      let a := χ ∘ e
      let T (z : E) := a (Pplus z) ^ 2 / 2 * C (Pplus z)
      ContDiff ℝ 2 T ∧
      (∀ i k, physicalTraceNativeSummandPriced S B 2
        (Real.sqrt (units.hbar * (2 * s.band j))) (A i k)) ∧
      (∀ z, let v := Pplus z
        let a₀ := ‖a v‖
        let a₁ := ‖fderiv ℝ a v‖
        let a₂ := ‖iteratedFDeriv ℝ 2 a v‖
        let C₀ := ∑ i, ∑ k, (A i k).valuePrice U v
        let C₁ := ∑ i, ∑ k, (A i k).slopePrice U v
        let C₂ := ∑ i, ∑ k, (A i k).secondPriceBound U v
        ‖T z‖ ≤ a₀ ^ 2 / 2 * C₀ ∧
        ‖fderiv ℝ T z‖ ≤ (a₀ * a₁ * C₀ + a₀ ^ 2 / 2 * C₁) * ‖Pplus‖ ∧
        ‖iteratedFDeriv ℝ 2 T z‖ ≤
          (a₀ ^ 2 * C₂ / 2 + 2 * a₀ * a₁ * C₁ + (a₁ ^ 2 + a₀ * a₂) * C₀) * ‖Pplus‖ ^ 2) ∧
      (ContDiff ℝ 2 (physicalTraceNativeSmoothExterior S β) ∧
        ∀ (white : HilbertBasis ℕ ℝ screenSpace) (z : E) (w : screenSpace),
          rep (Pplus z) =ᵐ[volume] frameRep w →
          let Fs := physicalTraceNativeSmoothExterior S β
          HasSum (fun n => a (Pplus z) ^ 2 / 2 * ((4 : ℝ)⁻¹ *
            (fderiv ℝ (fderiv ℝ Fs) w (white n) (U (Pplus z) (white n)) +
              fderiv ℝ (fderiv ℝ Fs) w (U (Pplus z) (white n)) (white n) +
              fderiv ℝ (fderiv ℝ Fs) w (U (Pplus z) (white n)) (U (Pplus z) (white n)))))
            (T z)) ∧
      ∀ (z : E) (w : screenSpace) (u : Amp), 2 ≤ s.band j →
        rep (Pplus z) =ᵐ[volume] frameRep w →
        frameRep w =ᵐ[volume] registeredTrace_highBand (s.band j) u →
        (∀ y ∈ closedBall (0 : Space3) (s.band j),
          β =ᶠ[𝓝 (nativeCollarProjectedLabel S (DS.translate y u))]
            nativeCollarLiteralQuotient S F) →
        (∀ y ∉ closedBall (0 : Space3) (s.band j),
          probePower S.probe (S.project (DS.translate y u)) ≤ S.edge / 2) →
        HasSum (fun n => a (Pplus z) ^ 2 / 2 * ((4 : ℝ)⁻¹ *
          (fderiv ℝ (fderiv ℝ literal) w (white n) (U (Pplus z) (white n)) +
            fderiv ℝ (fderiv ℝ literal) w (U (Pplus z) (white n)) (white n) +
            fderiv ℝ (fderiv ℝ literal) w (U (Pplus z) (white n)) (U (Pplus z) (white n)))))
          (T z) := by
  let S := nativeRadialScalarStage S₀
  have hModes : S.modes = (nativeRadialMeshSpeciesCoordinates s j).modes := rfl
  have hProject : S.project = nativeRadialPhysicalProject s j := nativeRadialScalarStage_project S₀
  have hScalar (z : E) : toEnergy units (scalar (rep z)) = scalar (toEnergy units (rep z)) := by
    funext k c
    cases c <;> simp [scalar, toEnergy, weightedAmp]
  have hProbeEnergy (z : E) : Amplitude (toEnergy units (scalar (rep z))) := by
    rw [hScalar]
    exact amplitude_scalar_part (hEnergy z)
  have hProbeNorm (z : E) : normAmp (toEnergy units (scalar (rep z))) ≤ ‖z‖ := by
    rw [hScalar]
    exact (normAmp_scalar_part_le (hEnergy z)).trans (hNorm z)
  exact physicalTrace_priced_installed_cutoff S hModes F β hβ B hB hInactive basis rep hRep
    hProbeEnergy hProbeNorm hAdd hSmul
    (physicalTrace_energyMap rep hEnergy hNorm hAdd hSmul S)
    (physicalTrace_energyMap_measurable rep hEnergy hNorm hAdd hSmul S hModes)
    (by norm_num)
    (physicalTrace_energyMap_norm_le rep hEnergy hNorm hAdd hSmul S hModes hProject hRep)
    (physicalTrace_energyMap_apply rep hEnergy hNorm hAdd hSmul S hModes)
    (physicalTrace_amplitudeMap S)
    (physicalTrace_amplitudeMap_measurable S)
    (fun w => (physicalTrace_amplitudeMap_continuous S).clm_apply continuous_const)
    (Real.sqrt_nonneg _)
    (physicalTrace_amplitudeMap_norm_le S)
    (physicalTrace_amplitudeMap_apply S)
    U white Pplus χ e hχ he

end QG.Scalar.Fields
