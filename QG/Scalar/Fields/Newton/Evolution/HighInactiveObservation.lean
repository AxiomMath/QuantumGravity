import QG.Scalar.Fields.Newton.Evolution.HighInactiveTime
import QG.Scalar.Fields.Newton.Activation.NewtonSelectedRadial
import QG.Scalar.Integration.Placement.RegisteredRadialGraph
import QG.Scalar.Dynamics.Radiation.Counting.ClosingListRareRegistered
import QG.Scalar.Dynamics.Radiation.Shares.BroadShareSteps

/-! Closing a registered high angular miss. The gradient of the free
ray and the time insertion refer to the same displaced column. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Fields

open ScalarModel Boson Witness Recognition QG.Approximation Scattering Canonical
open QG.Scalar.Dynamics.Radiation QG.Scalar.Dynamics.Einstein
open QG.Scalar.Integration.RegisteredContinuation (ChosenTrial)
open private installedBounds from QG.Scalar.Scattering.Collision.Generators.FullSignedComparison
open private rareReturn_registered_radial_lowerGain from QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingRegisteredLower
open private free_energy_ray_derivative from QG.Scalar.Dynamics.Radiation.Counting.LargeClassicalEndpoint

set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096

variable {c : Constants} {A : CollisionData} (S : RadialRegistration.Selection c A)
    {bits : ℕ → ℕ} {ℓ : ℕ → ℝ} {C₀ : ℝ} (trial : ChosenTrial S.fit completedSectors bits ℓ C₀)
    {U : UpperClock.Data S.design
      (physicalReserveData S.core.fullSignedRealization S.blocks (trialPhysicalLogCutoff c) S.reserve)}
    {r₀ cap horizon : ℝ} (D : QG.Scalar.Integration.RegisteredSlab c r₀ cap horizon)
    {axes : WeightedAxes} {m : ℕ → ℕ} (F : FactorFamily (elementaryBoundary c))
    (p : CutPlan F.finalLaws axes m) (o : OperatingData completedHilbert)
    (bnd : PhysicalRadialBounds S.low U) (hU : U.fit = S.fit)
    (hr : F.radial = RadialRegistration.factor S.core bnd)
    {L b : ℕ → ℝ} (hs : SmallSignal L b)

local notation "ops" => RadialRegistration.operating S.core o

include trial hU hr hs

/-- The installed signed collision and the six radial ends supply the
homogeneous bounds and all graph orders needed for the time insertion. -/
theorem high_selected_inactive_time {x : ℕ → Amp} (hx : BroadEntry c L b x)
    (hGap : ∀ᶠ n in atTop, let y := toEnergy c (x n)
      let d := L n * xNorm 0 y^2
      L n^(99/100:ℝ)/4 ≤ d ∧ d - ‖L n • flux y‖ ≤ L n^(95/100:ℝ)) :
    let y := fun n => toEnergy c (x n)
    BroadTimeSteps (D.factors F p ops) completedSectors L b y y (fun n => normAmp (y n)^2) := by
  let R₀ := RadialProduct.assemble S.low U bnd.mass bnd.above bnd.outside bnd.shift
    (f := RadialRegistration.factors F ops) (congrArg FactorMap.map hr)
  have hFlat : U.fit.flat = S.fit.flat := by rw [hU]
  obtain ⟨d₀,hd₀,hForward,hReverse⟩ := closingList_registered_radial_homogeneous
    (installedBounds S.core) S.core.fullSignedRealization_generator R₀ bnd.prescription
  have hGain := rareReturn_registered_radial_lowerGain S bnd F hr p o
  have hOrders := fun i : ℕ => QG.Scalar.Integration.registeredRadialProduct_power F p ops
    (rareReturnRegisteredRadial S bnd F hr p o) (hGain.1 false) (Nat.cast_nonneg i)
  exact high_inactive_time S trial (σ := S.core.fullSignedComparisonData)
    (pack := S.core.fullSignedPackets) R₀ hFlat rfl hd₀ hForward hReverse hOrders hs hx hGap

/-- The free energy and the whole ray gradient give the observation
at every closing entry in this part of the high range. -/
theorem high_selected_inactive_observation (δ : ℝ) :
    BroadShareObservation (D.background F p ops) S.design.windows δ S.blocks.a
      (D.factors F p ops) completedSectors L b (fun x => ∀ᶠ n in atTop,
        let y := toEnergy c (x n)
        let d := L n * xNorm 0 y^2
        L n^(99/100:ℝ)/4 ≤ d ∧ d - ‖L n • flux y‖ ≤ L n^(95/100:ℝ)) := by
  intro s x v _ hGap hx _ z
  have hTime := high_selected_inactive_time S trial D F p o bnd hU hr hs hx.entry hGap
  refine ⟨fun n t => t • z n,fun _ y => normAmp y^2,?_,?_,?_⟩
  · have hy := (hx.entry.labels hs.1 (tendsto_nhds_of_tendsto_nhdsWithin hs.2) S.design.windows).1
    filter_upwards [hy.smooth] with n hValid
    exact ⟨by simp [normAmp_zero], fun t _ =>
      free_energy_ray_derivative (Geometry.Dirichlet.amplitude_norm_of_order (hValid.1 0)).1 t⟩
  · intro i
    refine ⟨0,le_rfl,.of_forall fun n t _ => ?_⟩
    rw [sub_self,zero_mul,Geometry.xNorm_zero]
    exact ⟨Geometry.x_zero i,le_rfl⟩
  · simpa only [one_smul] using hTime

end QG.Scalar.Fields
