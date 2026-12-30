import QG.Scalar.Laboratory.Communication.WorkingSpace.PulseLabels
import QG.Scalar.Laboratory.Communication.WorkingSpace.PhysicalBlock
import QG.Scalar.Laboratory.Communication.WorkingSpace.ControllerBlock
import QG.Scalar.Laboratory.Communication.Controllers.ControllerScale
import QG.Scalar.Laboratory.Communication.WorkingSpace.ScaleUnits

/-! The fixed unit table presents the true installed state in two
equivalent ways, even when the unit and installed fields differ. -/

noncomputable section
open scoped Classical

namespace QG.Scalar.Measurements.Laboratory.UnitController
open ScalarModel Boson Canonical.InstalledSupply Canonical.Timing AlignedReset
open ScalarModel.Lab (Program Frequency Means Step Envelopes)

set_option autoImplicit false
set_option maxHeartbeats 950000

variable {c : Constants} {x : Realized c} {w₀ w : Field x} {n m r j order : ℕ}
  {E₀ : Equipment w₀ 1 n} {install₀ : Program → State x.H}
  {F₀ : Canonical.Spares.Frame E₀.D m} {ε M ρ κ δ R η : ℝ}
  {P : UnitTable E₀ install₀ F₀ ε M ρ κ δ}

/-- This presentation keeps the original controller index r on all
pulse sums. It can therefore be tested before the choice of a band
or adjusted physical frame. -/
def Presented (K : UnitController E₀ install₀ F₀ P R η r)
    (e : ℕ ≃ Occupations (StageIndex n) m r) (w : Field x) (j : ℕ)
    (E : Envelopes) (s : Preset) (σ : State x.H) : Prop :=
  let y := PresetTable.means E₀ install₀ s
  let a (k : Frequency r) : Low (StageIndex n) m r → ℕ := Sum.elim 0 (QG.Scalar.Laboratory.occupiedClock (s, k) false)
  let z (k : Frequency r) := (P s).circle.initial k / ((P s).circle.weight r : ℂ)
  let W := w.W (dilate (physicalS j) (referencePilot F₀ y j))
  ∀ T, BandReader x E₀.B j T →
    ∃ D : Columns x.H (Low (StageIndex n) m r → ℕ),
      PhysicalLadders w j (referenceLowQ F₀ K.bank j) (referenceLowP F₀ K.bank j) D ∧
      σ.vec = zeroExtendColumn e (pulseColumn D a z W
        (x.J (T.adjoint ((packet_vector_memLp E j E₀.B.vac).toLp _)))) ∧
      σ.vec = zeroExtendColumn e
        (fun b => x.J (T.adjoint ((packet_vector_memLp E j
          (x.J.symm (pulseColumn D a z W x.o b))).toLp _)))

/-- A change of programme indices leaves the prepared columns exactly
as in the unit table, once the common means and pulse have been identified. -/
theorem presented_physicalState (E : Equipment w (physicalS j) n)
    (U : StockBand E.modes j ε) (K : UnitController E₀ install₀ F₀ P R η U.r)
    (hJ : x.J E₀.B.vac = x.o)
    (hModes : U.modes = ScaledBank.bank E₀.B (PresetScale.unit_fock E₀) E.hS K.bank)
    {F : Canonical.Spares.Frame U.D m} (Z : Frame U F order)
    (hc : Z.clock = clockAmp U.modes)
    (hq : Z.q = dilate (physicalS j) ∘ referenceQ x (physicalS j) F₀.q)
    (hp : Z.p = dilate (physicalS j) ∘ referenceP x (physicalS j) F₀.q F₀.p)
    (e : ℕ ≃ Occupations (StageIndex n) m U.r) (s : Preset)
    {y : Means (StageIndex n)} {g : List (Step (StageIndex n))} {dates : List (ℝ × ℝ)}
    (C : Circle U.D (physicalS j) ε y g dates) (hw : 0 < C.weight U.r)
    (hy : y = PresetTable.means E₀ install₀ s) (hψ : C.ψ = (P s).circle.ψ) :
    K.Presented e w j U.E s (physicalState e Z C hw s) := by
  subst y
  obtain ⟨hQ,hP,hf⟩ := installed_referencePulseLabels F₀ K.bank Z
    (PresetTable.means E₀ install₀ s) E₀.B (PresetScale.unit_fock E₀) E.hS hModes hc hq hp
  intro T hT
  obtain ⟨D,hShift,hD,hState⟩ := hT.exists_physicalBlock Z C E₀.a E₀.b E₀.hx hJ hQ hP hf
  refine ⟨D, ⟨hShift,hD⟩, ?_⟩
  simpa only [Circle.weight, Circle.initial, hψ] using hState e hw s

end QG.Scalar.Measurements.Laboratory.UnitController
