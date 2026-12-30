import QG.Scalar.Laboratory.Communication.Controllers.ChargePrice
import QG.Scalar.Laboratory.Controls.LabOpeningFlagChannel

/-! The passage bill from the actual joint wait, retaining its flags,
and from the actual blank input at the same date. -/

noncomputable section

open scoped Classical

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab QG.Canonical.Timing QG.Scalar.Records Witness
open private QG.Scalar.Laboratory.labFlagChannel_exists from QG.Scalar.Laboratory.Controls.LabOpeningFlagChannel

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {K : Hilbert} {β : Type} [Fintype β]

/-- A single normal joint output keeps the original supply, signed
field wait and complete flag algebra. -/
theorem passage_fullFlags (supply : Supply β x.H K) (split : Split x.H (Register (Option β)) K)
    (dt : ℝ) :
    ∃ Φ : Channel (Register β) K,
      FullFlags supply split split (waitMap x (c.length*dt)) Φ.pull := by
  let W := Witness.rotation (x.wait (c.length*dt))
  obtain ⟨C, hC⟩ := QG.Scalar.Laboratory.labFlagChannel_exists split split W
  let Φ := postChannel supply.output C
  refine ⟨Φ, ⟨W, fun B => (Witness.rotationPull _ B).symm⟩, ⟨Φ, fun _ => rfl⟩, ?_⟩
  intro B F
  rw [postChannel_pull, hC, show W.pull B = waitMap x (c.length*dt) B from Witness.rotationPull _ B]

/-- The given field presentation is the marginal of the actual
joint output, so its four-charge law is the same joint reading. -/
theorem passageCharge_of_reduced {supply : Supply β x.H K} {split : Split x.H (Register (Option β)) K}
    {dt : ℝ} {input : State (Register β)} {field : State x.H}
    (hReduced : Reduced (supply.output.pull ∘ split.left.pull ∘ waitMap x (c.length*dt)) input field)
    (hFinite : FiniteCharge x field) :
    PassageCharge supply split dt input field := by
  obtain ⟨Φ, hFlag⟩ := passage_fullFlags supply split dt
  obtain ⟨joint, hJoint⟩ := Witness.channelState Φ input
  have hJointReduced : Reduced Φ.pull input joint := fun B => (hJoint B).symm
  have hField : Reduced split.left.pull joint field := by
    intro B
    have hMarg := hFlag.2.2 B 1
    rw [split.right.total, mul_one, mul_one] at hMarg
    rw [hJointReduced, hMarg]
    exact hReduced B
  refine ⟨joint, Φ.pull, hFlag, hJointReduced, hField, hFinite, ?_⟩
  intro E hE
  rw [probability, ← hField, Witness.readProjection _ _ hE, Complex.ofReal_re]
  rfl

/-- The debit and work in the bill are the signed means of the actual
supply, output and separately evolved blank. The two square charge
bounds are hypotheses on the given reduced field presentations. -/
theorem passageDebit_of_reduced_chargeErrors
    {supply : Supply β x.H K} {split : Split x.H (Register (Option β)) K}
    {dt ε : ℝ} {j : ℕ} (zero : β) {input : State (Register β)} {field blank : State x.H}
    (hScale : baseMass j + 1 ≤ (physicalS j)^(0.05 : ℝ)) (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1)
    (hStock : FiniteCharge x supply.stock)
    (hField : Reduced (supply.output.pull ∘ split.left.pull ∘ waitMap x (c.length*dt)) input field)
    (hBlank : Reduced (supply.output.pull ∘ split.left.pull ∘ waitMap x (c.length*dt)) (stateAt zero) blank)
    (hFieldCharge : chargeError x field (c.mass*baseMass j, 0) (ε/4*c.mass))
    (hBlankCharge : chargeError x blank (c.mass*baseMass j, 0) (ε/4*c.mass)) :
    passageDebit supply split zero input dt (fourMean x field - fourMean x supply.stock)
      (fourMean x field - fourMean x blank).1 j ε := by
  have hc : 0 < c.mass := Real.sqrt_pos.2 (div_pos c.quantum c.gravity)
  have hε : 0 ≤ ε/4*c.mass := by positivity
  have hActual := (finiteCharge_fourMean_of_chargeError hε hFieldCharge).1
  have hVacant := (finiteCharge_fourMean_of_chargeError hε hBlankCharge).1
  exact ⟨hStock, field, blank, passageCharge_of_reduced hField hActual,
    passageCharge_of_reduced hBlank hVacant, rfl, rfl,
    (fourMean_work_le_of_chargeErrors hε hε hFieldCharge hBlankCharge).trans (by nlinarith),
    prices_of_chargeError hScale hε₀ hε₁ hFieldCharge hBlankCharge,
    prices_of_chargeError hScale hε₀ hε₁ hBlankCharge hBlankCharge⟩

end QG.Scalar.Measurements.Laboratory
