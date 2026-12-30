import QG.Scalar.Fields.Newton.Activation.HighJetPolynomial
import QG.Scalar.Fields.Newton.Activation.HighJetCopy
import QG.Scalar.Fields.Newton.Activation.HighSignedRate
import QG.Scalar.Fields.Newton.Activation.HighSelectedPolynomial
import QG.Scalar.Fields.Newton.Activation.NewtonOrderedCopy
import QG.Scalar.Fields.Newton.Activation.NewtonPolynomialBudget

/-! Both fitted polynomial substitutions and one ordered copy at either physical edge. -/

noncomputable section

open Filter Set
open scoped Polynomial ContDiff

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral QG.Scalar.Dynamics.Radiation
open Scattering Canonical.CellRegion
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredContinuation (ChosenTrial WindowTests)
open QG.Scalar.Laboratory (newtonWindowCost)
open private trialOrderedHeight trialOrderedBiasCorrection trialOrderedDamping trialOrderedGuard
  from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedWick

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

variable {c : Constants} {A : CollisionData} (S : RadialRegistration.Selection c A)
    {bits : ℕ → ℕ} {ℓ : ℕ → ℝ} {C₀ : ℝ} (trial : ChosenTrial S.fit completedSectors bits ℓ C₀)
    {E : QG.Scalar.Integration.ScheduleInputs} {cost rate old : ℕ → ℝ} {first : ℕ}
    {I : Set ℝ} {L : ℕ → ℝ} {i : ℕ → ℕ} {y : ℕ → ℝ → Amp}

/-- A copy written with the three compressed operators of the selected edge. -/
def highSelectedCopy (j : ℕ) (r : ℝ) {q : ℝ} (hq : 1 ≤ q) : Op completedHilbert :=
  let a := S.blocks.a
  let op := highEdgeOps c S.blocks.a_pos bits ℓ j r hq
  let p := highSelectedPolynomials S trial j
  let M := (1 - 3 * Real.exp (-(j : ℝ))) • Polynomial.aeval op.1 p.1
  trialOrderedEnergyCopy (base c) trialProfiles j q r (trialOrderedHeight (bits j)) a p.2
    (trialOrderedBiasCorrection j) (trialOrderedDamping j) (trialOrderedGuard a j)
    M op.2.1 op.2.2

/-- The two Planck factors apply at different points of the physical
word. The factor m⁻³ precedes the slack measurement, and m⁻² multiplies
the final energy. The first-edge sine will also enter the signed sum. -/
theorem high_selected_copy
    (windows : WindowTests E (newtonWindowCost cost rate) S.design.windows first)
    (hRate : ∀ᶠ j in atTop, highSignedRate c C₀ ℓ S.blocks.a bits old j ≤ |rate j|)
    (hL : Tendsto L atTop atTop)
    (hNear : ∀ᶠ n in atTop, HighNearScale S.design.windows (L n) (i n))
    (hI : IsCompact I) (hNonempty : I.Nonempty)
    (curve : HighShellCurve c S.design.windows S.blocks.a I L (fun n => scale (i n)) y)
    {q : ℝ} (edge : q = 1 ∨ q = 2) (hq : 1 ≤ q) :
    let j n := S.design.windows.stage (scale (i n))
    let z n f := newtonOrderedCenter c trialProfiles (j n) q (scale (i n))
      (trialOrderedHeight (bits (j n))) f (L n)
    let p n := highSelectedPolynomials S trial (j n)
    let w n f := newtonDyadWick S.design S.blocks.a (fun k => bits k) ℓ f (L n) (i n) q
    HighJet c I L y (fun n => highSelectedCopy S trial (j n) (scale (i n)) hq)
      (fun n f => newtonOrderedCopyValue c S.blocks.a (j n) (bits (j n))
        (p n).1 (p n).2 (z n f) (w n f)) ∧
    HighJet c I L y (fun n => trialOrderedRead (base c) trialProfiles (j n) q (scale (i n))
      (trialOrderedHeight (bits (j n))) (trialOrderedSineSymbol S.blocks.a) 1)
      (fun n f => trialOrderedSineSymbol S.blocks.a (z n f)) := by
  intro j z p w
  let a := S.blocks.a
  let d := trial.stages.b₀*a^3
  let H n := trialOrderedHeight (bits (j n))
  have hd : 0 < d := mul_pos trial.stages.positive (pow_pos S.blocks.a_pos _)
  have hLog := Real.tendsto_log_atTop.comp hL
  have raw := high_selected_raw S trial windows (hRate.mono fun _ h => high_signed_rate_raw h)
    hL hNear (y := y) (curve.date.mono fun _ hc =>
      ⟨hc.smooth,hc.weighted,hc.continuous,fun s => (hc.near s).2⟩) I edge hq
  obtain ⟨sine,cosine,step,sub,len⟩ := high_ordered_read S trial windows
    (hRate.mono fun _ h => high_signed_rate_ordered h) hL hNear hI curve q
  obtain ⟨α,bias,damping,guard,_,price⟩ := high_signed_prices windows hRate hL hNear
  have tests := high_selected_polynomial S trial hL hNear curve edge hq
  have sat := HighJet.polynomial raw.1 hL hI hNonempty hd (g := fun _ => id)
    (fun _ => contDiff_id) (fun n => (p n).1) (fun k => high_subpower_const hLog _)
    (fun k hk => (tests k hk).mono fun _ hn s hs => (hn s hs).1)
  have mass := sat.smul hL hI α
  have slack : HighJet c I L y (fun n => highSelectedSlackOp S trial (j n) (scale (i n)) hq)
      (fun n f => highSelectedSlackValue S trial (i n) q f (L n)) :=
    (mass.smul hL hI (high_subpower_const hLog (c.mass⁻¹ ^ 3))).add len hL
  have evalSlack := slack.polynomial hL hI hNonempty trial.positive
    (fun n => newton_slack_smooth a (H n)) (fun n => (p n).2) price
    (fun k hk => (tests k hk).mono fun _ hn s hs => (hn s hs).2)
  have gate := high_jet_gate hL hI sine cosine step evalSlack
  have copy := high_jet_copy hL hI mass gate sub raw.2.1 raw.2.2 bias damping guard
  refine ⟨(copy.smul hL hI (high_subpower_const hLog (c.mass⁻¹ ^ 2))).congr ?_,sine⟩
  refine .of_forall fun n => ⟨?_,fun _ => rfl⟩
  exact (trialOrderedEnergyCopy_eq (base c) trialProfiles (j n) q (scale (i n)) (H n) a
    (p n).2 (trialOrderedBiasCorrection (j n)) (trialOrderedDamping (j n))
    (trialOrderedGuard a (j n)) _ _ _).symm

end QG.Scalar.Fields
