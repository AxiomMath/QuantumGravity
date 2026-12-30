import QG.Scalar.Integration.ClockLines.RegisteredLinePaidLaunch
import QG.Scalar.Fields.Energy.Traces.RegularEnergyGateLabels

/-! A single raw mesh collar for the full energy gate. The mesh has
a positive frequency floor at each dyad. The price of the unit-width
cutoff will depend on its rank, independently of the raw radius. -/

noncomputable section
open Filter Set

namespace QG.Scalar.Integration.RegisteredClockBlocks

open ScalarModel ScalarModel.BH Boson QG.Canonical.BH QG.Canonical.ClockMargins
open Fields QG.Scalar.Geometry NativeAntiWickCoherent
open private gateMesh_label_energy_bound from QG.Scalar.Fields.Energy.Traces.RegularEnergyGateLabels

set_option autoImplicit false
set_option synthInstance.maxSize 4096

variable {J : ℝ} {a : Canonical.BH.Pair J} {A : ScheduleInputs}
  {extra : StageSchedule A → ScheduleInputs}
  {D : RegisteredClockStarts a A extra} {N : ℕ}

/-- The radius is fixed before either path. In particular it applies
also at the endpoints of the gate, uniformly in spatial translation. -/
theorem LineLaunch.rawBounds (L : LineLaunch D N) :
    let s := D.schedule N
    ∃ Q : ℕ → ℝ, (∀ j, 0 ≤ Q j) ∧
      (∀ j (z : Amp), X 0 (toEnergy units z) → xNorm 0 (toEnergy units z) ≤ L.collar.radius j →
        ∀ x : Space3, ‖label (L.V.stage j).modes (DS.translate x z)‖ ≤ Q j) ∧
      ∀ P : FittedPath s a, P.symbols.energy = nativeCollarFittedEnergy L.V.stage L.F →
      ∃ j₀ : ℕ, ∀ i : Bool, ∀ᶠ R : ℝ in atTop, ∀ t ∈ Icc 0 (2 * activation s R / R),
        ∀ j ≥ j₀, R * e₀ (P.z i R t) ∈ tsupport (s.χ j) →
        ∀ (f : Bool) (x : Space3),
          let z := native R j (regularHeatScheduledPath (referencePath a) P.z f i R t)
          ‖label (L.V.stage j).modes (DS.translate x z)‖ ≤ Q j := by
  intro s
  choose b hb hOff using regularEnergyGate_mesh_frequency_floor s
  let c j := (Real.sqrt (units.hbar * b j))⁻¹
  let Q j := c j * max 0 (L.collar.radius j)
  have hc (j : ℕ) : 0 ≤ c j := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have bound (j : ℕ) (z : Amp) (hz : X 0 (toEnergy units z))
      (hM : xNorm 0 (toEnergy units z) ≤ L.collar.radius j) (x : Space3) :
      ‖label (L.V.stage j).modes (DS.translate x z)‖ ≤ Q j := by
    refine (gateMesh_label_energy_bound _ (hb j) ?_ hz x).trans
      (mul_le_mul_of_nonneg_left (hM.trans (le_max_right _ _)) (hc j))
    rw [L.V.modes j]
    exact hOff j
  refine ⟨Q, fun j => mul_nonneg (hc j) (le_max_left _ _), bound, ?_⟩
  intro P hP
  obtain ⟨j₀, hCentres⟩ := L.cap P hP
  refine ⟨j₀, fun i => ?_⟩
  filter_upwards [hCentres i] with R hR t ht j hj hGate f x
  obtain ⟨_, hz, hM⟩ := hR t ht j hj hGate f
  exact bound j _ hz hM x

end QG.Scalar.Integration.RegisteredClockBlocks
