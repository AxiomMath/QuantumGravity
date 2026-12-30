import QG.Scalar.Fields.Newton.Evolution.HighInactiveResponse
import QG.Scalar.Fields.Newton.Activation.NewtonSelectedRadial
import QG.Scalar.Dynamics.Radiation.SoftModes.PulseClassicalLimit

/-! The high angular miss at the two registered applications. Both
use the selected factor, the signed laboratory date and the incoming
strength, including at a non-annular Einstein prefix. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson Witness Recognition QG.Approximation Scattering Canonical
open QG.Scalar.Dynamics.Radiation QG.Scalar.Dynamics.Einstein
open RadialRegistration (base)
open QG.Scalar.Integration.RegisteredContinuation (ChosenTrial)
open private response_annular_label_weight from QG.Scalar.Fields.Probes.Moments.ResponseSquareVacuumTwist

set_option autoImplicit false
set_option maxHeartbeats 2600000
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
    {δ : ℝ} {L b : ℕ → ℝ} {x v : ℕ → Amp} {u : Amp} (hs : SmallSignal L b)
    (hGap : ∀ᶠ n in atTop, let y := toEnergy c (x n)
      let d := L n * xNorm 0 y^2
      L n^(99/100:ℝ)/4 ≤ d ∧ d - ‖L n • flux y‖ ≤ L n^(95/100:ℝ))
    {P : (ℕ → Amp) → Prop}

local notation "ops" => RadialRegistration.operating S.core o

include trial hU hr hs hGap

/-- The broad comparison and the all-order expansion after restriction
to the common physical chart. -/
theorem high_selected_inactive_motion (hx : BroadEntry c L b x) (T : ℝ) :
    BroadMotion (D.final F p ops) completedSectors L (broadFrameLabel c L x)
      (broadFrameLabel c L (fun n => freeFlight T (x n)))
      (fun n => pulseRadialWait (D.factors F p ops) (L n*T)) := by
  let R₀ := RadialProduct.assemble S.low U bnd.mass bnd.above bnd.outside bnd.shift
    (f := RadialRegistration.factors F ops) (congrArg FactorMap.map hr)
  have hFlat : U.fit.flat = S.fit.flat := by rw [hU]
  obtain ⟨⟨V,hV⟩,hVac⟩ := high_inactive_motion S trial (σ := S.core.fullSignedComparisonData)
    (pack := S.core.fullSignedPackets) R₀ hFlat rfl hs.1
    (hs.2.mono_right nhdsWithin_le_nhds) hx hGap T
  exact ⟨⟨V,hV.graph,hV.price⟩,hVac⟩

/-- Theorem 3 on arbitrary weighted amplitudes. The source is the second derivative of the
original gradient at the physical vacuum. -/
theorem high_selected_inactive_response {X : Realized c} (e : Canonical.Background X)
    (hδ : 0 < δ) (hx : ResponseShareJet c S.design.windows δ S.blocks.a L b x u v)
    (T : ℝ) (hP : P (fun n => freeFlight T (x n))) :
    ResponseHighWait e S.design.windows δ S.blocks.a (D.factors F p ops)
      completedSectors L b P x u T := by
  let R₀ := RadialProduct.assemble S.low U bnd.mass bnd.above bnd.outside bnd.shift
    (f := RadialRegistration.factors F ops) (congrArg FactorMap.map hr)
  have hFlat : U.fit.flat = S.fit.flat := by rw [hU]
  obtain ⟨y,hy,hI,⟨V,hV⟩,hStep,hLimit⟩ :=
    high_inactive_response S trial (σ := S.core.fullSignedComparisonData)
      (pack := S.core.fullSignedPackets) R₀ hFlat rfl e hδ hs hx hGap T hP
  exact ⟨y,hy,hI,⟨V,hV.graph,hV.price⟩,hStep,hLimit⟩

/-- Theorem 4 on annular first amplitudes. The registered pulse theorem identifies the
coefficient for every representative of the return. -/
theorem high_selected_inactive_wait {N j₀ : ℕ} {η : ℝ} {C : WickVertexCubeFamily N}
    (Z : QG.Scalar.Integration.RegisteredSplitting.Choice c C 25 η j₀ S.design.windows)
    (hδ : 0 < δ) (hx : BroadShareExpansion c S.design.windows δ S.blocks.a L b x u v)
    (T : ℝ) (hP : P (fun n => freeFlight T (x n))) :
    BroadActiveWait D.e (lateShear c) S.design.windows δ S.blocks.a
      (D.factors F p ops) completedSectors L b P x u T := by
  have hMotion := high_selected_inactive_motion S trial D F p o bnd hU hr hs hGap hx.entry T
  have hu := high_inactive_limit hs hδ S.blocks.a_pos hx.entry hx.linear.1
    (response_annular_label_weight hx.linear) hx.first hGap
  have hC : PulseCoefficientLimit (x := base c) D.e Z.window completedSectors
      (newtonCubicContact C Z.window) (lateShear c) :=
    pulseCoefficientLimit (newtonSelectedPackets S D F p o) rfl Z.scheduled
      (newton_cubic_contacts C Z.window) (D.background F p ops)
  intro z hz he r hp
  refine ⟨_,hP,(hx.entry.flight T).intervals,hMotion,?_,
    high_inactive_pulse (b := b) (x := x) hC hs.1 S.design.windows δ S.blocks.a T z hz he hp hu⟩
  simp only [sub_self]
  exact broad_input_zero _

end QG.Scalar.Fields
