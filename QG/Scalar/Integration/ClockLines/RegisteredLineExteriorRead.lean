import QG.Scalar.Fields.Energy.Traces.PhysicalTraceHighEnergyRead
import QG.Scalar.Fields.Energy.Traces.PhysicalTraceNativeLocalizationExterior
import QG.Scalar.Fields.Energy.Traces.PhysicalTraceNativeLocalizationOrbit
import QG.Scalar.Fields.Energy.Traces.RegularEnergyPhysicalTraceGerm

/-! Exterior probe bounds on the same signed native energy read as the local correction. -/

noncomputable section

open Filter MeasureTheory Metric Set

namespace QG.Scalar.Integration.RegisteredClockBlocks

open ScalarModel ScalarModel.BH Boson QG.Canonical.BH.FractionSymbol
open QG.Scalar.Fields QG.Scalar.Geometry
open NativeAperture NativeAntiWickCoherent NativeMeshInputSymbol
open private nativeAnnular_uniform_lt from QG.Scalar.Fields.Energy.Traces.PhysicalTraceNativeLocalizationExterior
open private nativeProbePower_congr from QG.Scalar.Fields.Energy.Traces.PhysicalTraceNativeLocalizationOrbit

set_option autoImplicit false
set_option synthInstance.maxSize 4096

/-- The radial mesh and the annular probes preserve both exterior margins
when the physical amplitude is read in the signed high band. The jet
integrand and translated local correction vanish on a common exterior
neighborhood. -/
theorem lineExterior_read {s : Schedule} {j : ℕ} (S₀ : Stage s j) (hb : 2 ≤ s.band j)
    (hModes : S₀.modes = (nativeRadialMeshSpeciesCoordinates s j).modes)
    (hProject : S₀.project = nativeRadialPhysicalProject s j)
    (hSupp : ∀ i k, (s.band j)^2 < ‖k‖ → S₀.probe i k = 0)
    (x : screenSpace) (u : Amp) (hx : frameRep x =ᵐ[volume] u)
    (χ : ℝ → ℝ) (F H : SignedFreeNativeEnergy (s.band j) → ℝ) (δ R : ℝ)
    (hP : ∀ y ∉ closedBall (0 : Space3) (s.band j),
      probePower S₀.probe (S₀.project (DS.translate y u)) ≤ 3 * S₀.edge / 4)
    (hB : ∀ y ∉ closedBall (0 : Space3) (s.band j),
      probePower S₀.probe (DS.translate y u) ≤ 3 * S₀.edge / 4) :
    let z := signedFreeNativeHighEnergy (s.band j) x
    let U := physicalTraceNativeLocalizedCorrection (nativeRadialScalarStage S₀)
      ((show (0 : ℝ) ≤ 2 by norm_num).trans hb) χ F H δ R
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ ∀ w ∈ ball z ρ, ∀ y ∉ closedBall (0 : Space3) (s.band j),
      physicalTraceRegisteredJetIntegrand S₀ hb U w y = 0 ∧
        U (physicalTrace_translateNativeEnergy (s.band j) y w) = 0 := by
  intro z U
  have hHigh : signedFreeNativeEnergyRep z =ᵐ[volume] registeredTrace_highBand (s.band j) u := by
    refine (signedFreeNativeHighEnergy_read (s.band j) x).trans ?_
    filter_upwards [hx] with k hk
    by_cases h : ‖k‖ ≤ (s.band j)^2 <;> simp [registeredTrace_highBand, h, hk]
  have hProj (y : Space3) :
      S₀.project (DS.translate y (signedFreeNativeEnergyRep z)) = S₀.project (DS.translate y u) := by
    have hLabel := (physicalTrace_translate_projected_congr S₀ y hHigh).trans
      (registeredTrace_highBand_projectedLabel S₀ hModes hb u y)
    exact congrArg (amplitude S₀) ((nativeCollarEnergyCoordinates S₀).injective hLabel)
  let S := nativeRadialScalarStage S₀
  have hProjected (y : Space3) (hy : y ∉ closedBall (0 : Space3) (s.band j)) :
      physicalTraceNativeAnnularPower S (physicalTrace_installedMeshEnergy S₀ hb y z) ≤
        3 * S.edge / 4 := by
    rw [physicalTrace_nativeAnnularPower_projected, nativeRadialScalarStage_project,
      ← hProject, hProj y]
    exact hP y hy
  have hUpper (y : Space3) (hy : y ∉ closedBall (0 : Space3) (s.band j)) :
      physicalTraceNativeAnnularPower S (physicalTrace_translateNativeEnergy (s.band j) y z) ≤
        3 * S.edge / 4 := by
    rw [physicalTrace_nativeAnnularPower_upper]
    change probePower S₀.probe (DS.translate y (signedFreeNativeEnergyRep z)) ≤ 3 * S₀.edge / 4
    rw [← regularEnergyProbePower_eq_stage, nativeProbePower_congr S₀ hHigh y]
    refine le_trans ?_ (hB y hy)
    rw [← regularEnergyProbePower_eq_stage]
    unfold regularEnergyProbePower
    apply le_of_eq
    refine Finset.sum_congr rfl fun i _ => congrArg (fun v : ℂ => ‖v‖ ^ 2) ?_
    unfold pairAmp
    refine integral_congr_ae (.of_forall fun k => ?_)
    by_cases hk : ‖k‖ ≤ (s.band j)^2
    · simp [DS.translate, registeredTrace_highBand, hk]
    · simp [hSupp i k (lt_of_not_ge hk)]
  obtain ⟨ρ₁, hρ₁, hρ₁le, hJet⟩ :=
    physicalTrace_nativeLocalizedCorrection_exterior_margin S₀ hb χ F H δ R z hProjected hUpper
  obtain ⟨ρ₂, hρ₂, _, hUniform⟩ := nativeAnnular_uniform_lt S z
  refine ⟨min ρ₁ ρ₂, lt_min hρ₁ hρ₂, (min_le_left _ _).trans hρ₁le, fun w hw y hy => ?_⟩
  refine ⟨hJet w (ball_subset_ball (min_le_left _ _) hw) y hy, ?_⟩
  have hBelow := hUniform w (ball_subset_ball (min_le_right _ _) hw)
    (physicalTrace_translateNativeEnergy (s.band j) y)
    ((physicalTrace_translateNativeEnergy_norm _ y).trans (by norm_num)) (hUpper y hy)
  exact (physicalTrace_nativeLocalizedCorrection_inactive S _ χ F H δ R hBelow).eq_of_nhds

end QG.Scalar.Integration.RegisteredClockBlocks
