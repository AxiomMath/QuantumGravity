import QG.Scalar.Laboratory.Communication.WorkingSpace.ColumnExtension
import QG.Scalar.Laboratory.Communication.Offers.UnitController
import QG.Scalar.Laboratory.Communication.WorkingSpace.PulseBlock
import QG.Scalar.Laboratory.Communication.WorkingSpace.PulsePrice
import QG.Scalar.Fields.Operators.MixedLadders

/-! The unit controller's original pulse columns on the combined ordinary
working, spare and clock occupation decomposition. -/

noncomputable section
open Set
open scoped Classical

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel Boson Canonical.Timing Canonical.InstalledSupply
open ScalarModel.Lab (Program Frequency pilotShift)
open AlignedReset AlignedSupply

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w₀ : Field x} {n m r : ℕ}
  {ε M ρ κ δ R η : ℝ}

/-- One combined occupation decomposition presents the ordinary axes for
every field and gives the literal normalized pulse for each preset and
each enumeration. -/
theorem UnitController.exists_ordinaryBlock (E₀ : Equipment w₀ 1 n)
    (install : Program → State x.H) (F : Canonical.Spares.Frame E₀.D m)
    {P : UnitTable E₀ install F ε M ρ κ δ} (K : UnitController E₀ install F P R η r) :
    let q := Sum.elim F.q (modeQ ∘ clockAmp K.bank)
    let p := Sum.elim F.p (modeP ∘ clockAmp K.bank)
    ∃ D : Columns x.H (Low (StageIndex n) m r → ℕ),
      Shift q p ∧
      (∀ (w : Field x) i, ladderAt D (LinearIsometryEquiv.refl ℂ x.H.E) (w.freeΦ (q i)) (w.freeΦ (p i)) i) ∧
      ∀ (e : ℕ ≃ Occupations (StageIndex n) m r) (s : Preset),
        (K.pulse e s).vec = zeroExtendColumn e
          (pulseColumn D (fun k : Frequency r => Sum.elim 0 (QG.Scalar.Laboratory.occupiedClock (s, k) false))
            (fun k => (P s).circle.initial k / ((P s).circle.weight r : ℂ))
            (E₀.B.displacement (∑ i, (-PresetTable.means E₀ install s i (-1)) • F.p (.inl i))) x.o) := by
  let q := Sum.elim F.q (modeQ ∘ clockAmp K.bank)
  let p := Sum.elim F.p (modeP ∘ clockAmp K.bank)
  let _ : Finite Preset := Fields.preset_finite
  let _ : Fintype (Clock r) := Fintype.ofFinite _
  have hShift : Shift q p := QG.Scalar.Laboratory.working_clock_shift F K.bank K.sharp.disjoint
  obtain ⟨D, hD⟩ := Fields.ordinary_ladders E₀.a E₀.B E₀.b E₀.hx w₀ hShift
  refine ⟨D, hShift, ?_, ?_⟩
  · intro w i a v
    have hQ₀ := Fields.field_ordinary x E₀.a E₀.B E₀.b E₀.hx w₀ (hShift.1 i).1
    have hP₀ := Fields.field_ordinary x E₀.a E₀.B E₀.b E₀.hx w₀ (hShift.1 i).2
    have hQ := Fields.field_ordinary x E₀.a E₀.B E₀.b E₀.hx w (hShift.1 i).1
    have hP := Fields.field_ordinary x E₀.a E₀.B E₀.b E₀.hx w (hShift.1 i).2
    obtain ⟨hQa, hPa⟩ := hD i a v
    exact ⟨(hQ.2 _ _).mp ((hQ₀.2 _ _).mpr hQa), (hP.2 _ _).mp ((hP₀.2 _ _).mpr hPa)⟩
  · intro e s
    funext i
    have hClock : ∀ k, ladderAt K.T (LinearIsometryEquiv.refl ℂ x.H.E)
        (w₀.freeΦ (modeQ (clockAmp K.bank k))) (w₀.freeΦ (modeP (clockAmp K.bank k))) k := by
      simpa only [clockAmp, K.sharp.modes] using K.ladder
    have hZero := ordinaryReset_pilotShift_mem_dialZero F e E₀.a E₀.B E₀.b E₀.hx
      K.bank K.sharp.disjoint K.T hClock (PresetTable.means E₀ install s)
    have hDisplacement : x.F.D = E₀.B.displacement :=
      congrArg (fun Z : BoundaryData c x.H => Z.fock.D) E₀.hx
    have hPilot : pilotShift E₀.modes (PresetTable.means E₀ install s) =
        E₀.B.displacement (∑ l, (-PresetTable.means E₀ install s l (-1)) • F.p (.inl l)) := by
      rw [pilotShift, hDisplacement]
      simp_rw [(F.first _).2]
    rw [K.pulse_eq, ← ordinaryPulseState_vec F e K.T (P s).circle (K.weight s).2 s hZero,
      ordinaryPulseState_matrixUnits F E₀.a E₀.B E₀.b E₀.hx K.bank K.sharp.disjoint
        D hD K.T hClock e (P s).circle (K.weight s).2 s hZero]
    simp only [hPilot, zeroExtendColumn, pulseColumn]

end QG.Scalar.Measurements.Laboratory
