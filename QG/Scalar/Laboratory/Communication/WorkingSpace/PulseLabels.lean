import QG.Scalar.Laboratory.Communication.WorkingSpace.ClockLabels
import QG.Scalar.Laboratory.Communication.WorkingSpace.ReferencePilot

/-! The pilot is a finite real synthesis of the addressed reference
momenta, and its installed label commutes with the same dilation. -/

noncomputable section

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel Boson Canonical.InstalledSupply Canonical.Timing
open ScalarModel.Lab (Means Ordinary)

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {ι : Type} [Fintype ι]
  {w₀ w : Field x} {A₀ : OscFrame w₀ ι} {A : OscFrame w ι}
  {D₀ : Ordinary A₀} {j m order : ℕ} {ε : ℝ}
  {U : StockBand A j ε} {F : Canonical.Spares.Frame U.D m}

/-- The pilot uses only the addressed slots of the corrected momentum
list, before dilation. -/
def referencePilot (F₀ : Canonical.Spares.Frame D₀ m) (y : Means ι) (j : ℕ) : Amp :=
  ∑ i, (-y i (-1)) • referenceP x (physicalS j) F₀.q F₀.p (.inl i)

theorem ReferenceLabel.pilot (F₀ : Canonical.Spares.Frame D₀ m) (y : Means ι)
    (hw : ∀ i, WeightedLabel (F₀.q i) ∧ WeightedLabel (F₀.p i)) :
    ReferenceLabel (fun j => referencePilot F₀ y j) (∑ i, (-y i (-1)) • F₀.p (.inl i)) :=
  ReferenceLabel.real_sum (fun i => -y i (-1)) fun i =>
    (ReferenceLabel.axes x F₀.pairs hw (.inl i)).2

/-- The installed labels satisfy all three exact identities used by the
physical pulse block. -/
theorem installed_referencePulseLabels (F₀ : Canonical.Spares.Frame D₀ m)
    (B : DialBank x U.r) (P : Frame U F order) (y : Means ι) (S : Sectors x.H)
    (hF : x.F = S.fock c.hbar) (hL : 0 < physicalS j)
    (hB : U.modes = ScaledBank.bank S hF hL B) (hc : P.clock = clockAmp U.modes)
    (hq : P.q = dilate (physicalS j) ∘ referenceQ x (physicalS j) F₀.q)
    (hp : P.p = dilate (physicalS j) ∘ referenceP x (physicalS j) F₀.q F₀.p) :
    Sum.elim P.q (modeQ ∘ P.clock) = dilate (physicalS j) ∘ referenceLowQ F₀ B j ∧
    Sum.elim P.p (modeP ∘ P.clock) = dilate (physicalS j) ∘ referenceLowP F₀ B j ∧
    (∑ i, (-y i (-1)) • P.p (.inl i)) = dilate (physicalS j) (referencePilot F₀ y j) := by
  obtain ⟨hQ, hP⟩ := installed_referenceLowAxes F₀ B P S hF hL hB hc hq hp
  refine ⟨hQ, hP, ?_⟩
  rw [referencePilot, dilate_real_sum, hp]
  rfl

end QG.Scalar.Measurements.Laboratory
