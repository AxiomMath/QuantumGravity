import QG.Scalar.Dynamics.Einstein.Transport.OrbitTurns
import QG.Scalar.Dynamics.Einstein.Transport.OrbitReached
import QG.Scalar.Dynamics.Einstein.ReferenceFlow.OrbitRegular
import QG.Scalar.Dynamics.Einstein.Transport.OrbitTurnPrices

/-! The registered forward and inverse turns preserve the reached labels. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel ScalarModel.BH Boson Witness QG.Approximation Fields QG.Scalar.Integration Scattering Radiation
open QG.Scalar.Integration.RegisteredNearby (NewtonRows PhysicalWord)
open QG.Scalar.Integration.RegisteredSplitting (outerWord)
open Scattering.RadialRegistration (base)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2600000
set_option maxRecDepth 4096

set_option backward.isDefEq.respectTransparency false in
theorem registered_orbit_turns {c : Constants} {r₀ cap horizon : ℝ}
    (D : RegisteredSlab c r₀ cap horizon) {P : WeightedAxes} {m : ℕ → ℕ}
    (F : FactorFamily (elementaryBoundary c)) (p : CutPlan F.finalLaws P m)
    (o : OperatingData completedHilbert)
    {A : CollisionData} {S : RadialRegistration.Selection c A}
    {N j₀ visible : ℕ} {η δ : ℝ} {C : WickVertexCubeFamily N}
    {Z : RegisteredSplitting.Choice c C 25 η j₀ S.design.windows}
    {Y : NewtonRows Z visible S.fit.region.carrierStart δ S.blocks.a}
    {motion : Bool → QG.Scalar.Laboratory.NewtonLocalGroup c} {s : Schedule} {first : ℕ}
    {d d' : ℕ → ℝ} {shell : ℕ → Op completedHilbert}
    (Q : PhysicalWord S Y motion s first d d' shell)
    (hReg : F.regular.map = (Z.regular (outerWord Q.U₀ Q.Ug Q.Sa Q.Ss Q.R)).map)
    (hF : QG.Scalar.Laboratory.NewtonLocalRotation Z motion)
    (hPay : ∀ᶠ l in atTop, rareReturn_scheduledClosing_stageThreshold (S.design.windows.stage l) ≤ l)
    (hδ : 0 < δ) (hW : TrialOnsets S.design.windows)
    (hSpace : (opening_square_space Y hW S.design.g).choose ≤ d)
    (hFirst : 1 ≤ S.design.windows.stage (r first))
    {U : Set History} {P' : (ℕ → ℝ) → (ℕ → Amp) → Prop}
    (reach : OrbitReach (lateShear c) S.design.windows U P') (prices : OrbitTurnPrices Q P') :
    OrbitTurns (D.factors F p o) (lateShear c) completedSectors P' := by
  let f : Factors (base c) := { D.factors F p o with }
  constructor
  · intro L a hL hl ha hb hSize
    have hKick := orbit_bounded_shear (lateShear c) hL hl hb
    obtain ⟨φ, hφ, q, j, R, pass, hq, hFit, hLimit, hCut⟩ :=
      orbit_regular_forward Q f (lateShear c) hReg hF hPay hδ hW hSpace hFirst hL hl hb
        (prices.forward hL ha hKick hSize true)
    have hTop := hφ.tendsto_atTop
    have hReached := prices.pass (hL.comp hTop) (reach.subseq ha hφ) (hKick.subseq hTop) pass
    exact ⟨φ, hφ, q, R, hReached, ⟨hb.subseq hTop, hq, hFit, hLimit, hCut⟩⟩
  · intro L p hL hl hp hb hSize
    obtain ⟨φ, hφ, x, j, V, pass, _, hFit, hLimit, hCut⟩ :=
      orbit_regular_backward Q f (lateShear c) hReg hF hPay hδ hW hSpace hFirst hL hl hb
        (prices.forward hL hp hb hSize false)
    have hTop := hφ.tendsto_atTop
    have hL' := hL.comp hTop
    have hb' := hb.subseq hTop
    have hx := pass.entry Z.scheduled hL' hb'
    have hReached := prices.pass hL' (reach.subseq hp hφ) hb' pass
    exact ⟨φ, hφ, x, V, hReached, ⟨hb', hx, hFit, hLimit, hCut⟩⟩

end QG.Scalar.Dynamics.Einstein
