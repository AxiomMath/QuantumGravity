import QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingAmbient
import QG.Scalar.Laboratory.Newton.Probes.NewtonHitPositive
import QG.Scalar.Laboratory.NewtonEscapeSensor
import QG.Scalar.Fields.Energy.Contact.RelativeEntryEnergy

/-! Classical entrance bounds on the compact family of prescribed seeds. -/

noncomputable section

open Filter Set QG.ScalarModel QG.ScalarModel.Null QG.Boson
open QG.Geometry (plane_bounds smallData_plane)
open QG.Scalar.Laboratory.PilotGrazingAmbient (seedLabel seedLabel_spec)
open scoped Topology

namespace QG.Scalar.Measurements.Stations

open private radialSquared from QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingAmbient
open private chart_energy_ray_pos from QG.Scalar.Laboratory.Newton.Probes.NewtonHitPositive
open private momentum_shift_zero from QG.Scalar.Laboratory.NewtonEscapeSensor
open private labelEnergyAmplitude from QG.Scalar.Fields.Energy.Contact.RelativeEntryEnergy
open private energyData_amplitude from QG.Scalar.Geometry.Normalization.LabelHessian

set_option autoImplicit false

/-- The two fixed Schwartz labels in the ambient seed formula. -/
def stationEntrance_seedDirections (χ : Test) : Fin 2 → Label :=
  ![momentumPulse χ, momentumPulse (radialSquared χ)]

private def entranceSeedPlane (χ : Test) : Param →ₗ[ℝ] Label :=
  (LinearMap.fst ℝ ℝ ℝ).smulRight (stationEntrance_seedDirections χ 0) +
    (LinearMap.snd ℝ ℝ ℝ).smulRight (stationEntrance_seedDirections χ 1)

private def entranceSeedParameters (c : Constants) (θ : Param) : Param :=
  let s := Real.sqrt (θ.1 / (Real.pi * c.G))
  (s, -θ.2 * s)

private theorem entranceSeedParameters_continuous (c : Constants) :
    Continuous (entranceSeedParameters c) := by
  unfold entranceSeedParameters
  fun_prop

private theorem entranceSeedParameters_center (c : Constants) (a η : ℝ) (hη : 0 ≤ η) :
    entranceSeedParameters c (Real.pi * c.G * η^2, a) = (η, -a * η) := by
  have h := mul_div_cancel_left₀ (η^2) (mul_pos Real.pi_pos c.gravity).ne'
  simp [entranceSeedParameters, h, Real.sqrt_sq hη]

private theorem entranceSeedParameters_tendsto (c : Constants) (a : ℝ) :
    Tendsto (fun η : ℝ => entranceSeedParameters c (Real.pi * c.G * η^2, a))
      (𝓝[>] 0) (𝓝 0) := by
  have h : Continuous (fun η : ℝ => (η, -a * η)) :=
    continuous_id.prodMk (continuous_const.mul continuous_id)
  refine ((h.tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with η hη
  exact (entranceSeedParameters_center c a η hη.le).symm

private theorem entranceSeed_closedBall {β : Param} {p : Param → Prop}
    (hp : ∀ᶠ θ in 𝓝 β, p θ) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ θ ∈ Metric.closedBall β r, p θ := by
  obtain ⟨ρ,hρ,hBall⟩ := Metric.eventually_nhds_iff.mp hp
  filter_upwards [Ioo_mem_nhdsGT hρ] with r hr θ hθ
  exact hBall ((Metric.mem_closedBall.mp hθ).trans_lt hr.2)

/-- Every seed image lies in the span of the two fixed directions. -/
theorem stationEntrance_seedImage_span (c : Constants) (χ : Test) (K : Set Param) :
    seedLabel c χ '' K ⊆ Submodule.span ℝ (range (stationEntrance_seedDirections χ)) := by
  rintro _ ⟨θ, _, rfl⟩
  let P := Submodule.span ℝ (range (stationEntrance_seedDirections χ))
  have h₀ : stationEntrance_seedDirections χ 0 ∈ P :=
    Submodule.subset_span (Set.mem_range_self 0)
  have h₁ : stationEntrance_seedDirections χ 1 ∈ P :=
    Submodule.subset_span (Set.mem_range_self 1)
  let q := entranceSeedParameters c θ
  change q.1 • stationEntrance_seedDirections χ 0 + q.2 • stationEntrance_seedDirections χ 1 ∈ P
  exact P.add_mem (P.smul_mem _ h₀) (P.smul_mem _ h₁)

/-- The same seed family lies inside any prescribed small-data radius
after sufficiently decreasing the central strength and the ball radius. -/
theorem stationEntrance_seedSmallData (c : Constants) (χ : Test) (a : ℝ) {s : ℝ} (hs : 0 < s) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ᶠ r in 𝓝[>] (0 : ℝ),
      ∀ z ∈ seedLabel c χ '' Metric.closedBall (Real.pi * c.G * η^2, a) r, smallData s z := by
  have hSmall := smallData_plane (entranceSeedPlane χ) hs
  filter_upwards [(entranceSeedParameters_tendsto c a).eventually hSmall.eventually_nhds]
    with η hη
  let β : Param := (Real.pi * c.G * η^2, a)
  have hLocal : ∀ᶠ θ in 𝓝 β, smallData s (seedLabel c χ θ) :=
    (entranceSeedParameters_continuous c).continuousAt.eventually hη
  filter_upwards [entranceSeed_closedBall hLocal] with r hBall
  rintro z ⟨θ,hθ,rfl⟩
  exact hBall θ hθ

/-- For each fixed shape, sufficiently small positive central strengths
admit compact closed parameter balls with positive chart energy and
bounded energy amplitudes for the commuting seeds throughout the ball. -/
theorem stationEntrance_seedBounds {c : Constants} (C : Chart c) {χ : Test}
    (hχ : Completion χ) (a : ℝ) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ᶠ r in 𝓝[>] (0 : ℝ),
      let K := Metric.closedBall (Real.pi * c.G * η^2, a) r
      IsCompact (seedLabel c χ '' K) ∧
        ∃ m > (0 : ℝ), ∃ M > (0 : ℝ), ∀ θ ∈ K,
          let z := seedLabel c χ θ
          commutingShift z = 0 ∧ m ≤ C.energy z ∧ normAmp (energyData c z) ≤ M := by
  let L := entranceSeedPlane χ
  have hParameters := entranceSeedParameters_continuous c
  have hSeed : Continuous (seedLabel c χ) :=
    L.continuous_of_finiteDimensional.comp hParameters
  have hNorm : Continuous (fun θ => normAmp (energyData c (seedLabel c χ θ))) := by
    let A := (labelEnergyAmplitude c).comp L
    have hA : Continuous (fun θ => ‖A (entranceSeedParameters c θ)‖) :=
      (A.continuous_of_finiteDimensional.comp hParameters).norm
    convert hA using 1
    funext θ
    exact (ampLp_norm (energyData_amplitude c (seedLabel c χ θ))).symm
  have hShift (θ : Param) : commutingShift (seedLabel c χ θ) = 0 := by
    let z := seedLabel c χ θ
    have hz := seedLabel_spec c χ θ
    have he : z = momentumPulse z.2.2 := Prod.ext hz.1 (Prod.ext hz.2.1 rfl)
    change commutingShift z = 0
    rw [he, momentum_shift_zero]
  have hCenter (η : ℝ) (hη : 0 ≤ η) :
      seedLabel c χ (Real.pi * c.G * η^2, a) = η • L (1, -a) := by
    change L (entranceSeedParameters c (Real.pi * c.G * η^2, a)) = _
    rw [entranceSeedParameters_center c a η hη, ← map_smul]
    congr 1
    ext <;> simp [smul_eq_mul, mul_comm]
  have hz : L (1, -a) ≠ 0 := by
    intro hzero
    have hχ₀ : χ 0 = 1 := hχ.2.self_of_nhds
    have hs := (seedLabel_spec c χ (Real.pi * c.G * (1 : ℝ)^2, a)).2.2 0
    rw [hCenter 1 zero_le_one, one_smul, hzero] at hs
    simp [hχ₀, (mul_pos Real.pi_pos c.gravity).ne'] at hs
  have hRay := chart_energy_ray_pos C hz
  have hAnalytic := (plane_bounds C L).energy
  have hLine := entranceSeedParameters_tendsto c a
  filter_upwards [hRay, hLine.eventually hAnalytic.eventually_analyticAt,
    (self_mem_nhdsWithin : ∀ᶠ η : ℝ in 𝓝[>] 0, η ∈ Ioi 0)] with η hPos hLocal hη
  let β : Param := (Real.pi * c.G * η^2, a)
  let m : ℝ := C.energy (seedLabel c χ β) / 2
  let M : ℝ := normAmp (energyData c (seedLabel c χ β)) + 1
  have hE : 0 < C.energy (seedLabel c χ β) := by
    rw [show seedLabel c χ β = η • L (1, -a) from hCenter η hη.le]
    exact hPos
  have hEnergy : ContinuousAt (fun θ => C.energy (seedLabel c χ θ)) β := by
    change ContinuousAt (fun θ => C.energy (L (entranceSeedParameters c θ))) β
    exact hLocal.continuousAt.comp hParameters.continuousAt
  have hLower : ∀ᶠ θ in 𝓝 β, m < C.energy (seedLabel c χ θ) :=
    hEnergy.eventually_const_lt (half_lt_self hE)
  have hUpper : ∀ᶠ θ in 𝓝 β, normAmp (energyData c (seedLabel c χ θ)) < M :=
    hNorm.continuousAt.eventually_lt_const (lt_add_one _)
  filter_upwards [entranceSeed_closedBall (hLower.and hUpper)] with r hBounds
  change IsCompact (seedLabel c χ '' Metric.closedBall β r) ∧
    ∃ m > (0 : ℝ), ∃ M > (0 : ℝ), ∀ θ ∈ Metric.closedBall β r,
      commutingShift (seedLabel c χ θ) = 0 ∧ m ≤ C.energy (seedLabel c χ θ) ∧
        normAmp (energyData c (seedLabel c χ θ)) ≤ M
  refine ⟨(isCompact_closedBall β r).image hSeed, m, half_pos hE, M, ?_, ?_⟩
  · have hNonneg : 0 ≤ normAmp (energyData c (seedLabel c χ β)) := Real.sqrt_nonneg _
    exact add_pos_of_nonneg_of_pos hNonneg zero_lt_one
  · intro θ hθ
    have h := hBounds θ hθ
    exact ⟨hShift θ, h.1.le, h.2.le⟩

end QG.Scalar.Measurements.Stations
