import QG.Scalar.Measurements.Stations.Variation.StationRestoredKernel
import QG.Scalar.Measurements.Stations.Rays.StationIncidentSource

/-! The physical incident kernel agrees with compact Euler images and with the rim-fixed gauges. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Measurements.Stations

open Fields QG.Scalar.Laboratory QG.Boson QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open QG.Canonical.BH.RegularFlow

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 4096

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {b τ : ℝ} {z : Label}

open ScalarModel.Null Canonical.Null

variable {χ : Test} {θ : Param} {C : ℝ} {positive : Bool}
  {D : Diamond e b z}

private theorem incident_zero_of_sourceZero (U : StationEnergyFamily D positive)
    (J : StationCompactSource D) (hzero : sourceZero D J.val) :
    normAmp (U.incident J) = 0 := by
  have h : U.incident J =ᵐ[volume] 0 := by
    apply label_separates c (U.incident_valid J) zero_amplitude
    intro v
    have hpair := station_sourceZero_pair J.property hzero (faceWardVariation D v)
      (U.ward v).1 (U.ward v).2
    have hval : 2*c.hbar*(pairAmp (amplitude c.hbar v) (U.incident J)).im = 0 :=
      (U.dual J.slab v).symm.trans hpair
    simpa [pairAmp] using (mul_eq_zero.mp hval).resolve_left (mul_ne_zero two_ne_zero c.quantum.ne')
  rw [← ampLp_norm (U.incident_valid J),ampLp_congr (U.incident_valid J) zero_amplitude h,
    ampLp_zero,norm_zero]

/-- At the two marked physical families the incident kernel is exactly the
compact Euler image. This statement precedes all norm and density estimates. -/
theorem stationIncident_kernel (P : SeedDiamondRawInputs e z τ b)
    (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    (z = 0 ∨ Strict D C true) → StationConeControl D →
    ∀ (U : StationEnergyFamily D positive) (J : StationCompactSource D),
      (normAmp (U.incident J) = 0 ↔ sourceZero D J.val) ∧
      (sourceZero D J.val ↔ pureGauge D.g D.field D.domain b (U.A J.slab - U.R J.slab)) := by
  intro D hcase hCone U J
  obtain ⟨hR,hA,_⟩ := U.green J.slab
  have h₁ := incident_zero_of_sourceZero U J
  have h₂ := seed_sourceZero_of_pureGauge P hχ hz hCone J.property hR hA
  have h₃ (hn : normAmp (U.incident J) = 0) :
      pureGauge D.g D.field D.domain b (U.A J.slab - U.R J.slab) := by
    apply stationRestored_pureGauge P hχ hz hcase hCone J.property hR hA
    apply U.restored J.slab
    rw [← ampLp_norm (U.incident_valid J),StationEnergyFamily.incident,
      ampLp_neg (U.core J.slab).2,norm_neg,ampLp_norm (U.core J.slab).2] at hn
    exact hn
  exact ⟨⟨h₂ ∘ h₃,h₁⟩,⟨h₃ ∘ h₁,h₂⟩⟩

/-- The canonical zero test and the gauge witness follow from comparisons
on this source alone. -/
theorem stationIncident_profile_kernel (P : SeedDiamondRawInputs e z τ b)
    (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    (z = 0 ∨ Strict D C true) → StationConeControl D →
    ∀ (U : StationEnergyFamily D positive) (H : Harmonics) (J : StationCompactSource D),
    0 < C → halfNorm (U.read H J.val) / C ≤ normAmp (U.incident J) →
    normAmp (U.incident J) ≤ C * halfNorm (U.read H J.val) →
    (halfSq (U.read H J.val) = 0 ↔ sourceZero D J.val) ∧
    (halfSq (U.read H J.val) = 0 ↔ pureGauge D.g D.field D.domain b (U.A J.slab - U.R J.slab)) := by
  intro D hcase hCone U H J hC hl hu
  obtain ⟨h₀,h₁⟩ := stationIncident_kernel P hχ hz hcase hCone U J
  have h : halfSq (U.read H J.val) = 0 ↔ normAmp (U.incident J) = 0 := by
    constructor
    · intro h
      simp only [halfNorm,h,ENNReal.toReal_zero,Real.sqrt_zero,mul_zero] at hu
      exact hu.antisymm (Real.sqrt_nonneg _)
    · intro h
      rw [h] at hl
      have hnorm : halfNorm (U.read H J.val) = 0 :=
        le_antisymm (by simpa using (div_le_iff₀ hC).mp hl) (Real.sqrt_nonneg _)
      exact ((ENNReal.toReal_eq_zero_iff _).mp ((Real.sqrt_eq_zero (by positivity)).mp hnorm)).resolve_right
        (U.read_energy H J).1.2.1.ne
  exact ⟨h.trans h₀,h.trans (h₀.trans h₁)⟩

end QG.Scalar.Measurements.Stations
