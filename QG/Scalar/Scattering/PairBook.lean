import QG.Scalar.Scattering.PairRegistration
import QG.Scalar.Scattering.PairStationary
import QG.Scalar.Scattering.PairComparison.PairSplitting

/-! The independent site registration and operating record for the
pair prescription. Both plans use its own signed comparison, fitted
frame, calibration and two-colour rotation. -/

noncomputable section
namespace QG.Scalar.Scattering.RadialRegistration
open ScalarModel Witness Boson QG.Approximation Canonical Fields
open QG.Scalar.Integration.RegisteredSplitting (Choice ramp profile_spec profile_edges)

variable {c : Constants} {A : CollisionData} {τ : ℝ}
    (D : SmoothMixedCollision c A τ) (p : Packets (base c))

local notation "B₀" => adjusted A D.adjustment
local notation "p₀" => pairComparisonPackets p B₀ D.ratio_eq

namespace PairSelection
variable (o s : OperatingData completedHilbert)
local notation "ops" => pairOperating p B₀ D.ratio_eq o

local notation "X(" F "," plan ")" => QG.Scalar.Integration.finalCut F plan ops
local notation "f₀(" F "," plan ")" => QG.Scalar.Integration.registeredFactors F plan ops

set_option maxHeartbeats 1200000 in
/-- Register the actual eight maps and take all five pair readings on
that registration, including the marked waves and the whole outgoing
three-tensor loss. -/
theorem bookPair
    (S : PairSelection (x := before c (ops).comparison) p₀ A)
    {a : ℝ} {T : ParticleCalibration.Table c}
    (K : ParticleCalibration.Calibration c S.design.windows S.fit.region.carrierStart a
      S.blocks.trialPower T)
    {N q j₀ : ℕ} {ε : ℝ} {C : WickVertexCubeFamily N}
    (Z : Choice c C q ε j₀ S.design.windows)
    (Q : FactorMap (elementaryBoundary c))
    (F : FactorFamily (elementaryBoundary c))
    {P : WeightedAxes} {m k : ℕ → ℕ}
    (plan : CutPlan F.finalLaws P m) (stop : CutPlan F.stopLaws P k)
    (U : S.upper) (he : U.fit = S.fit)
    (hR : F.radial = factor (σ := (ops).comparison) (q := p₀) S U he) (hK : F.particle = K.particle)
    (hV : F.regular.map = Z.inner.map.trans Q.map)
    (hZ : SingleTransport (atCut F plan ops p₀) Z.inner.map)
    (hLow : QG.Scalar.Integration.LowSectorIdentities F)
    (hpl : ∀ v, finiteCount X(F,plan) 2 v → F.placement.map v = v)
    (hQ : ∀ v, finiteCount X(F,plan) 1 v → Q.map v = v)
    (hesc : FieldCutEscape X(F,plan) (fieldPlacement f₀(F,plan)))
    (hfree : CellFrame.decaysOnFree X(F,plan) (unitaryOp (H := (X(F,plan)).H) Q.map - 1))
    (hreg : ∀ out, FieldAction out (fieldFamilies X(F,plan)) (fieldFamilies X(F,plan)) (unitaryOp Q.map)) :
    QG.Scalar.Integration.RegisteredPair F plan stop ops s ∧ BookPair c B₀ := by
  refine ⟨QG.Scalar.Integration.registerPair F plan stop ops s, ?_⟩
  have h := registeredWaves (c := c) (A := A) (p := p₀) F plan ops S U he hR
    (a := a) (T := T) K hK (N := N) C (ramp c) (ρ := QG.Scalar.Integration.RegisteredSplitting.profile c)
    (profile_spec c).1 (profile_edges c).1 (profile_edges c).2
    (window := Z.window) Z.start (Z := Z.inner.map) (Q := Q.map)
    Z.rotation hZ hLow hpl hV hQ hesc hfree hreg
  obtain ⟨z,M,_,_,_,_,_,_,hfield⟩ := h.2.2
  exact pairBook_atCut D p F plan o h.1 (z := z) (M := M) h.2.1 hfield

end PairSelection
end QG.Scalar.Scattering.RadialRegistration
