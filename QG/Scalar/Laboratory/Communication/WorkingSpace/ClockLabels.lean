import QG.Scalar.Laboratory.Communication.WorkingSpace.AxisBudget
import QG.Scalar.Laboratory.Dials.ClockSupply
import QG.Scalar.Laboratory.Communication.WorkingSpace.AxisLabels
import QG.Scalar.Laboratory.Communication.Offers.ScaledBank

/-! The reference low axes use the corrected working and spare lists and
the unchanged ordinary clock quadratures. -/

noncomputable section

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel Boson Canonical.InstalledSupply Canonical.Timing
open ScalarModel.Lab (Ordinary)
open private dilate_mate_amp dilate_smul_amp from QG.Scalar.Fields.Returns.Closing.RareReturnWickDilation

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {ι : Type} [Fintype ι]
  {w₀ w : Field x} {A₀ : OscFrame w₀ ι} {A : OscFrame w ι}
  {D₀ : Ordinary A₀} {j m r order : ℕ} {ε : ℝ}
  {U : StockBand A j ε} {F : Canonical.Spares.Frame U.D m}

def referenceLowQ (F₀ : Canonical.Spares.Frame D₀ m) (B : DialBank x r) (j : ℕ) :
    Low ι m r → Amp :=
  Sum.elim (referenceQ x (physicalS j) F₀.q) (modeQ ∘ clockAmp B)

def referenceLowP (F₀ : Canonical.Spares.Frame D₀ m) (B : DialBank x r) (j : ℕ) :
    Low ι m r → Amp :=
  Sum.elim (referenceP x (physicalS j) F₀.q F₀.p) (modeP ∘ clockAmp B)

/-- At each low index, the reference quadratures approximate the ordinary
quadratures at every weighted inverse-power rate. -/
theorem ReferenceLabel.lowAxes (F₀ : Canonical.Spares.Frame D₀ m) (B : DialBank x r)
    (hw : ∀ i, WeightedLabel (F₀.q i) ∧ WeightedLabel (F₀.p i))
    (hB : Canonical.Spares.disjointClock F₀ B) (i : Low ι m r) :
    ReferenceLabel (fun j => referenceLowQ F₀ B j i) (Sum.elim F₀.q (modeQ ∘ clockAmp B) i) ∧
    ReferenceLabel (fun j => referenceLowP F₀ B j i) (Sum.elim F₀.p (modeP ∘ clockAmp B) i) := by
  cases i with
  | inl i => exact ReferenceLabel.axes x F₀.pairs hw i
  | inr i =>
    have hv := (QG.Scalar.Laboratory.working_clock_shift F₀ B hB).1 (Sum.inr i)
    exact ⟨ReferenceLabel.const hv.1 (WeightedLabel.clock B i).1,
      ReferenceLabel.const hv.2 (WeightedLabel.clock B i).2⟩

private theorem clockAmp_scaledBank (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    {L : ℝ} (hL : 0 < L) (B : DialBank x r) (i : Clock r) :
    clockAmp (ScaledBank.bank S hF hL B) i = dilate L (clockAmp B i) := by
  unfold clockAmp
  split_ifs
  · rw [ScaledBank.bank_f, dilate_mate_amp]
  · exact ScaledBank.bank_f S hF hL B _ _

/-- The installed low axes are the physical dilates of both reference
lists, including the reflected clock modes. -/
theorem installed_referenceLowAxes (F₀ : Canonical.Spares.Frame D₀ m)
    (B : DialBank x U.r) (P : Frame U F order) (S : Sectors x.H)
    (hF : x.F = S.fock c.hbar) (hL : 0 < physicalS j)
    (hB : U.modes = ScaledBank.bank S hF hL B) (hc : P.clock = clockAmp U.modes)
    (hq : P.q = dilate (physicalS j) ∘ referenceQ x (physicalS j) F₀.q)
    (hp : P.p = dilate (physicalS j) ∘ referenceP x (physicalS j) F₀.q F₀.p) :
    Sum.elim P.q (modeQ ∘ P.clock) = dilate (physicalS j) ∘ referenceLowQ F₀ B j ∧
    Sum.elim P.p (modeP ∘ P.clock) = dilate (physicalS j) ∘ referenceLowP F₀ B j := by
  refine ⟨?_, ?_⟩
  · funext i
    cases i with
    | inl i => exact congrFun hq i
    | inr i =>
      simp only [referenceLowQ, Sum.elim_inr, Function.comp_apply, hc, hB,
        clockAmp_scaledBank, modeQ, dilate_smul_amp]
  · funext i
    cases i with
    | inl i => exact congrFun hp i
    | inr i =>
      simp only [referenceLowP, Sum.elim_inr, Function.comp_apply, hc, hB,
        clockAmp_scaledBank, modeP, dilate_smul_amp]

end QG.Scalar.Measurements.Laboratory
