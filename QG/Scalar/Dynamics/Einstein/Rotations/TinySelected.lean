import QG.Scalar.Dynamics.Einstein.Rotations.TinySlab
import QG.Scalar.Dynamics.Radiation.PulseExpansion.PulseInnerMarked
import QG.Scalar.Integration.Experiments.RegisteredMarkedNewton

/-! The tiny relative measurement at the selected marked opening. -/

noncomputable section
open Filter Set MeasureTheory

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel ScalarModel.BH Witness Boson QG.Approximation Fields QG.Geometry
open Scattering Scattering.ParticleCalibration
open QG.Scalar.Integration.RegisteredEmission (PhysicalTuples)
open QG.Scalar.Integration.RegisteredClockBlocks (ofClock)
open QG.Scalar.Integration.RegisteredEnergyOrigin (operating Probe Grants)
open QG.Scalar.Geometry (CalibrationFit)
open private rareReturn_registered_radial_lowerGain from QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingRegisteredLower

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

variable {c : Constants} {r₀ cap horizon : ℝ} (D : QG.Scalar.Integration.RegisteredSlab c r₀ cap horizon)
    {A : CollisionData} (S : RadialRegistration.Selection c A)
    {σ : ℝ} {ℓ : ℕ → ℝ} {hℓ : ∀ j, 0 < ℓ j}
    (cal : Calibration c S.design.windows S.fit.region.carrierStart σ S.blocks.trialPower
      (einsteinTable c ℓ hℓ))
    {U : Canonical.UpperClock.Data S.design
      (physicalReserveData S.core.fullSignedRealization S.blocks (trialPhysicalLogCutoff c) S.reserve)}
    (rad : PhysicalRadialBounds S.low U)
    {a j₀ : ℕ} {ε : ℝ} {cube : WickVertexCubeFamily a}
    (Z : QG.Scalar.Integration.RegisteredSplitting.Choice c cube 25 ε j₀ S.design.windows)

local notation "X₀" => QG.Construction.ElementaryInputs.witness (elementaryInputs c)

/-- The exponent is fixed before the requested precision and works on
the whole normalized plane, including strengths below one quantum. -/
def TinyRange {x : Realized c} (w : Field x) (radius : ℝ) : Prop :=
  ∀ (n : ℕ) (z : Fin n → Label), ∃ η ∈ Ioo (0 : ℝ) 1, ∀ δ > (0 : ℝ), ∀ᶠ L in atTop,
    ∀ u ∈ Submodule.span ℝ (range z), freeEnergy u = 1 →
      ∀ b : ℝ, 0 < b → b ≤ L^(η-1) → smallData radius (b • u) →
        |rawMean x.D.energy (launch w (b • u) L) / (L * x.Q.cutoff.chart.energy (b • u)) - 1| < δ

set_option backward.isDefEq.respectTransparency false in
/-- Choose the floor before the table and all marked choices. The same
five-factor square as in the sourced entrance, together with the outer
ultrasoft identity, supplies the whole first relative-energy regime. -/
theorem eventually_tiny_selected :
    let j := Barriers.threshold c (D.e.bound * D.e.small)
    ∀ᶠ N : ℕ in atTop, ∀ {τ C₀ : ℝ}
      {sched : QG.Scalar.Binding.PrivateSchedule.Schedule X₀ QG.Scalar.Binding.radiusCalibration τ}
      {T : QG.Scalar.Binding.PrivateBinding.Table sched N} {O : QG.Scalar.Integration.RegisteredReserveInputs (.marked T)}
      (M : QG.Scalar.Integration.Marked.Opening O) (H : M.Bounds)
      (Q V : FactorMap (elementaryBoundary c))
      (m k : ℕ → ℕ) (ps : CalibrationFit → List Probe) (G : Grants),
      let P := QG.Scalar.Integration.calibratedPrincipal S cal rad (Z.regular Q) V
      let F := M.family H P
      let p := (QG.Scalar.Integration.registeredPlans F m k).1
      let o := operating S F ps G .final
      let X := QG.Scalar.Integration.finalCut F p o
      let f := QG.Scalar.Integration.registeredFactors F p o
      ∀ {J₁ : ℝ} (d : Canonical.BH.HighClock X f J₁) (E : FieldPrincipalEnclosure d),
      N ≤ d.s.floor → (ofClock F p o d).OnCarrier V → O.Q = (ofClock F p o d).Q V.map →
      PhysicalTuples X₀ C₀ N M.generators.generators → j/2 ≤ J₁ →
      (∀ u ∈ E.generators, Canonical.BodyPlacement.Supported X₀ u
        (fun _ k _ => j/2 ≤ ∑ i, frequency c (k i)^2)) →
      (∀ {t : ℝ}, 1 ≤ t → ∀ v : completedHilbert.E,
        (∀ n, ∀ᵐ q ∂volume, completedSectors.wave n v q ≠ 0 →
          (freeTotal c.hbar q).1 ≤ c.mass*t ∧ ∀ i, frequency c (q i) < (t^4)⁻¹) →
        Q.map v = v) →
      TinyRange (D.field F p o) D.s := by
  intro j
  filter_upwards [D.eventually_newtonSquare] with N hSquare
  intro τ C₀ sched T O M H Q V m k ps G P F p o X f J₁ d E hFloor carrier head tuples
    hThreshold high outer n z
  have low := hSquare M H P p o d E hFloor carrier head tuples hThreshold high
  have hFix := Radiation.rareReturn_outgoing_outer_fixes_low_energy
    (x := D.final F p o) completedSectors rfl Q.map outer (half_lt_self (planck_pos c))
  let R := rareReturnRegisteredRadial S rad F rfl p o
  have hGain : AppliedLowerGain R completedSectors (1/2) 0 0 :=
    (rareReturn_registered_radial_lowerGain S rad F rfl p o).2.2 (by norm_num) (by norm_num) 0 0
  exact tiny_relative_on_slab D F p o R hGain cube (QG.Scalar.Integration.RegisteredSplitting.ramp c)
    (QG.Scalar.Integration.RegisteredSplitting.profile_spec c).1 (QG.Scalar.Integration.RegisteredSplitting.profile_edges c).1
    (QG.Scalar.Integration.RegisteredSplitting.profile_edges c).2 Z.window Z.start Z.scheduled.cap_bound
    Z.inner.map Z.rotation Q (half_pos (planck_pos c)) hFix rfl (Barriers.threshold_pos c _) low z

end QG.Scalar.Dynamics.Einstein
