import QG.Scalar.Integration.Experiments.RegisteredNewtonRays
import QG.Scalar.Dynamics.Radiation.SoftModes.PowerPlacementCap
import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellSquare

/-! Exact fixation of the square and soft columns by the physical outer word. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel ScalarModel.BH Boson Witness Scattering Fields
open QG.Scalar.Integration QG.Scalar.Integration.RegisteredNearby QG.Scalar.Integration.RegisteredSplitting
open Radiation

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

/-- A late first dyad suffices for both fixation tests for every physical word
from the selected registration. -/
theorem opening_physical_fixation (c : Constants) {A : CollisionData}
    (S : RadialRegistration.Selection c A) :
    ∀ᶠ first : ℕ in atTop,
      ∀ {n j₀ visible : ℕ} {η δ : ℝ} {cube : WickVertexCubeFamily n}
        {Z : Choice c cube 25 η j₀ S.design.windows}
        {Y : NewtonRows Z visible S.fit.region.carrierStart δ S.blocks.a}
        {motion : Bool → QG.Scalar.Laboratory.NewtonLocalGroup c} {s : Schedule}
        {D D' : ℕ → ℝ} {shell : ℕ → Op completedHilbert}
        (word : PhysicalWord S Y motion s first D D' shell),
      let Q := outerWord word.U₀ word.Ug word.Sa word.Ss word.R
      PowerPlacementFix (RadialRegistration.base c) S.design.windows Q.map ∧
        ∀ {t : ℝ}, 1 ≤ t → ∀ v : completedHilbert.E,
          (∀ n, ∀ᵐ q ∂volume, completedSectors.wave n v q ≠ 0 →
            (freeTotal c.hbar q).1 ≤ c.mass*t ∧ ∀ i, frequency c (q i) < (t^4)⁻¹) →
          Q.map v = v := by
  filter_upwards [sharp_outer_fixation c S.design.windows] with first fixation
  intro n j₀ visible η δ cube Z Y motion s D D' shell word Q
  have hMass : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  have hRadius : 0 < r visible := pow_pos (by norm_num) _
  have hEdge : 0 < c.mass * r visible / 2 := div_pos (mul_pos hMass hRadius) zero_lt_two
  obtain ⟨square, soft⟩ :=
    fixation word.localRows word.globalRows word.anchor word.slow word.conversion hEdge
  exact ⟨⟨1, zero_lt_one, square.mono fun _ h v he hcap => (h v he hcap).1⟩,
    fun {t} ht v hv => (soft t ht v hv).1⟩

end QG.Scalar.Dynamics.Einstein
