import QG.Scalar.BlackHoles.Records.OpticalTransport.ArmedOpticalLift
import QG.Scalar.BlackHoles.Records.Outgoing.InstalledPinControl

/-! The capped armed optical operator has the same norm continuity
as the one-body matrix and a smooth compactly supported ramp. -/

noncomputable section
open Set
open scoped ContDiff

namespace QG.Scalar.Records

open ScalarModel ScalarModel.BH ScalarModel.BH.Driven
open QG.Canonical.BH.Driven QG.Canonical.RelayBank

variable {c : Constants} {x : Realized c} {F : Barrier} {d : Mesh} {R : ℝ}
variable {s₀ : ℕ} {t : Schedule F d R s₀} {L : Route t} {H : ScalarModel.Null.Harmonics} {δ : ℝ}
variable {E : Base x d R} {T : Ports E t}

open private beltRegisterSplit from QG.Scalar.BlackHoles.Records.OpticalTransport.ArmedOpticalLift

theorem cappedBeltGenerator_continuous (B : Belt x H L δ) (hB : Continuous B.generator) :
    Continuous (cappedBeltGenerator B) := by
  exact (cappedOccupationLift_continuous B.frame _).comp
    ((beltRegisterSplit L).right.pull.continuous.comp hB)

theorem armedBeltGenerator_continuous (B : Belt x H L δ) (Z : PortBank T) (scalar : ℝ)
    {ramp : ℝ → ℝ} (hB : Continuous B.generator) (hramp : Continuous ramp) :
    Continuous (armedBeltGenerator B Z scalar ramp) := by
  let J := transportSplit E.kit.split E.placed.symm
  let A := canonicalArmingOperator Z
  let cost := scalar * guard d R * bandwidth R
  change Continuous (fun q => ramp q •
    (A * (J.left.pull (cappedBeltGenerator B q) + cost • (1 : Op E.kit.H)) * A))
  exact hramp.smul ((continuous_const.mul
    ((J.left.pull.continuous.comp (cappedBeltGenerator_continuous B hB)).add continuous_const)).mul
    continuous_const)

theorem armedBeltGenerator_support (B : Belt x H L δ) (Z : PortBank T) (scalar : ℝ)
    (ramp : ℝ → ℝ) :
    tsupport (armedBeltGenerator B Z scalar ramp) ⊆ tsupport ramp := by
  apply closure_mono
  intro q hq
  by_contra h
  exact hq (by simp [armedBeltGenerator, armedOpticalLift, show ramp q = 0 from Function.notMem_support.mp h])

/-- One ramp covers all the actual launch-to-read intervals, including
overlapping ones. Its dates and support are fixed by the selected bank. -/
theorem opticalBankSwitch (bank : QG.Canonical.AppliedControls.Bank E t) {ready returned stop : ℝ}
    (hon : loadTime R + 2 < ready) (hstop : returned < stop)
    (hdates : ∀ u, ready ≤ (bank.launch u).first ∧ (bank.read u).last ≤ returned) :
    let ramp := pinScale (loadTime R + 2) ready returned stop
    (∀ n : ℕ, ContDiff ℝ n ramp) ∧ (∀ q, ramp q ∈ Icc (0 : ℝ) 1) ∧
      tsupport ramp ⊆ Icc (loadTime R + 2) stop ∧
      ∀ u, ∀ q ∈ Icc (bank.launch u).first (bank.read u).last, ramp q = 1 := by
  refine ⟨fun n => (pinScale_smooth _ _ _ _).of_le (by simp), pinScale_mem _ _ _ _,
    pinScale_support hon hstop, ?_⟩
  intro u q hq
  exact pinScale_one hon hstop ⟨(hdates u).1.trans hq.1, hq.2.trans (hdates u).2⟩

end QG.Scalar.Records
