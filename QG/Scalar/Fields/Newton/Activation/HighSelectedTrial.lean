import QG.Scalar.Fields.Newton.Activation.HighSelectedEstimate
import QG.Scalar.Dynamics.Radiation.Trials.BroadTrialPhysicalRows

/-! First variation of the whole fitted radiation trial. The energy
tested by the closing ray uses the same selection and physical
Hamiltonian as the signed propagation. -/

noncomputable section

open Filter Set MeasureTheory
open scoped Topology ContDiff

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Scattering QG.Scalar.Laboratory Geometry.Dirichlet
open QG.Scalar.Integration.RegisteredContinuation (ChosenTrial)
open QG.Scalar.Geometry (lower_X xNorm_nonneg)
open QG.Scalar.Dynamics.Radiation

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

variable {c : Constants} {A : CollisionData} (S : RadialRegistration.Selection c A)
    {bits : ℕ → ℕ} {ℓ : ℕ → ℝ} {C₀ : ℝ} (trial : ChosenTrial S.fit completedSectors bits ℓ C₀)
    (ha : S.blocks.a ≤ highFlightCap c) (hWide : ∀ᶠ j in atTop, highConeFloor c j ≤ ℓ j)
    (hAngular : HighTrialAngular S.design trial.stages)

include ha hWide hAngular

/-- Every retained row is represented globally on physical labels.
The bounds include the full closed collar at both shell edges. -/
theorem high_selected_physical_rows : BroadTrialPhysicalRows S trial := by
  intro m hm
  obtain ⟨δ,D,hδ,hD,hRows⟩ := high_trial_estimate S.design trial.stages trial.controls
    trial.positive (high_flight_size ha) trial.width
    (((high_cone_dilation c _).and hWide).mono fun _ h => h.1.trans h.2) hAngular hm
  refine ⟨D,hD.le,δ,hδ,?_⟩
  filter_upwards [hRows] with i hi
  intro L hL hs y hy hSmall _
  obtain ⟨hPrice,hValue,hEstimate⟩ := hi hL hs
  obtain ⟨R,hR,hEq,hTwo⟩ := high_row_scale (by omega : 2 ≤ m) hy
  obtain ⟨g,hg,hRep,_,hTop,_⟩ := (hEstimate hy hSmall hR hEq hTwo).1
  rw [newton_point_eq (hg 2),newton_point_eq (hy 2)] at hRep
  refine ⟨_,⟨hPrice.1,g,hg,hRep,hTop⟩,_,lt_add_one _,?_⟩
  intro f hf h _
  exact hValue hf h

/-- The uniform gradient estimate used by both the long wait and
the finite closing segment, at every smooth energy order. -/
theorem high_selected_trial_estimate (hW : TrialOnsets S.design.windows) :
    BroadTrialEstimate S trial :=
  broad_trial_estimate_of_physical_rows S trial hW
    (high_selected_physical_rows S trial ha hWide hAngular)

end QG.Scalar.Fields
