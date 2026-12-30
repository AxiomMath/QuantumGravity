import QG.Scalar.Scattering.LowerClock.LowerGainApplied
import QG.Scalar.Scattering.Radial.RadialSelection

/-! The lower closing-clock estimates hold on the product registered
with either choice of placement, on the original Fock coordinates. -/

noncomputable section
namespace QG.Scalar.Scattering.RadialRegistration.Selection
open ScalarModel Witness Boson Canonical QG.Approximation
open private installedBounds from QG.Scalar.Scattering.Collision.Generators.FullSignedComparison

variable {c : Constants} {A : CollisionData} (S : Selection c A)
local notation "V" => physicalReserveData S.core.fullSignedRealization S.blocks
  (trialPhysicalLogCutoff c) S.reserve

set_option maxHeartbeats 1600000 in
/-- Keep the fitted edges, the actual lower operator and the common
constants for each finite list of graph orders. The two graph estimates
apply to the raw defect used in the signed lower integral. -/
theorem registeredLowerGain {U : UpperClock.Data S.design V} (b : PhysicalRadialBounds S.low U)
    (F : FactorFamily (elementaryBoundary c)) (hF : F.radial = factor S.core b)
    {P : WeightedAxes} {m : ℕ → ℕ} (plan : CutPlan F.finalLaws P m)
    (o : OperatingData completedHilbert) :
    let ops := operating S.core o
    let q := atCut F plan ops S.core.fullSignedPackets
    let f := QG.Scalar.Integration.registeredFactors F plan ops
    ∃ R : RadialProduct.Data q A f,
      R.M = S.mesh ∧ R.low.apply = S.low.apply ∧ R.upper.fit.map = U.fit.map ∧
      (∀ out, R.EndGraphBounds out) ∧ LowerClockPrescription R.low ∧
      ∀ {loss : ℝ}, 0 < loss → loss < 1 →
        ∀ j ℓ : ℕ, AppliedLowerGain R completedSectors loss j ℓ := by
  intro ops q f
  have hf : F.radial.map = RadialProduct.comparison S.low U := congrArg FactorMap.map hF
  let R₀ := RadialProduct.assemble S.low U b.mass b.above b.outside b.shift
    (f := factors F ops) hf
  let R : RadialProduct.Data q A f := product F plan ops R₀
  have hG := (b.register (factors F ops) hf).1
  have h := b.prescription
  obtain ⟨G⟩ := h.gated
  let G' : LowerClockGatedOperator q A R.ϑ R.bands (c.mass * R.M.B) :=
    ⟨G.op,G.skew,G.energy,G.entry⟩
  have hp : LowerClockPrescription R.low := ⟨h.ordinary,h.rows,⟨G'⟩,h.half,h.shifts⟩
  refine ⟨R,rfl,rfl,rfl,fun out => product_graphs F plan ops R₀ out (hG out),hp,?_⟩
  intro loss hloss h₁ j ℓ
  exact lowerGain_applied R (coreBounds F plan ops (installedBounds S.core))
    S.core.fullSignedRealization_generator hp.ordinary hp.rows S.gain G'
    R.low.shifts.small.1 hp.half hp.shifts completedSectors rfl hloss h₁ j ℓ

end QG.Scalar.Scattering.RadialRegistration.Selection
