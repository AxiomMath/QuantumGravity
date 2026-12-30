import QG.Scalar.Laboratory.Communication.Offers.PresetHead
import QG.Scalar.Laboratory.Communication.Offers.PresetTable
import QG.Scalar.Laboratory.Communication.Offers.DialList
import QG.Scalar.Laboratory.Dials.ClockFourierInstalled

/-! The complete table of drives, clocks and ordinary preparations at
unit scale. The Fourier rank is chosen before the mode radius, the
occupation enumeration and the placement on the physical cut. -/

noncomputable section
open Filter Set
open scoped Classical ENNReal

namespace QG.Scalar.Measurements.Laboratory
open ScalarModel Boson Canonical.Timing Canonical.InstalledSupply QG.Scalar.Laboratory
open ScalarModel.Lab (Program pilotShift)
open SignedBank AlignedReset

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4000

variable {c : Constants} {x : Realized c} {w : Field x} {n m r : ℕ}
  (E : Equipment w 1 n) (install : Program → State x.H) (F : Canonical.Spares.Frame E.D m)

/-- One normalized programme for each preset, using the actual command
and switch tables and the same ordinary working decomposition. -/
abbrev UnitTable (ε M ρ κ δ : ℝ) :=
  ∀ s : Preset, StageCircles.Selected (S := 1) (ε := ε)
    (y := PresetTable.means E install s) (g := PresetTable.gates E install s)
    (slots := PresetTable.slots E install s) F M ρ κ n δ

variable {ε M ρ κ δ : ℝ}

/-- A single installed dial and conjugate drive for all programmes.
Both lifted errors use the very same individual pulse vectors. -/
structure UnitController (P : UnitTable E install F ε M ρ κ δ)
    (R η : ℝ) (r : ℕ) where
  modes : InstalledDialModes F r
  radius : ∀ s k z, z ∈ tsupport (modes.f s k) → ‖z‖ < R
  mateRadius : ∀ s k z, z ∈ tsupport (realMate (modes.f s k)) → ‖z‖ < R
  T : Columns x.H (Clock r → ℕ)
  ladder : ∀ i : Clock r,
    let f := if i.2 then realMate (modes.f i.1.1 i.1.2) else modes.f i.1.1 i.1.2
    ladderAt T (LinearIsometryEquiv.refl ℂ x.H.E) (w.freeΦ (modeQ f)) (w.freeΦ (modeP f)) i
  bank : DialBank x r
  D : ℝ
  nonneg : 0 ≤ D
  sharp : SharpStock modes T D R bank
  weight : ∀ s, 1 - ε ≤ (P s).circle.weight r ∧ 0 < (P s).circle.weight r
  d : Op x.H
  conjugate : conjugateRows bank d
  block : ∀ s, blockClock bank (P s).circle d s
  pulse : (ℕ ≃ Occupations (StageIndex n) m r) → Preset → State x.H
  pulse_eq : ∀ e s j, (pulse e s).vec j = ordinaryClockPulse T (P s).circle s
    (zeroClockCoordinate T (pilotShift E.modes (PresetTable.means E install s) ((ordinaryReset F e).vec j)))
  prepared : ∀ e s, Canonical.Spares.prepared F bank (P s).circle s (pulse e s) (ordinaryReset F e)
  centre : ∀ e s, CircleCentreEstimates (P s).trajectory bank s d conjugate.1 (pulse e s)
    (fun i => pilotShift E.modes (PresetTable.means E install s) ((ordinaryReset F e).vec i))
    (Equipment.ordinaryRows (j := 0) E) η

/-- No occupation cutoff appears in the writer or in the stock. An
arbitrarily small centre error is available after fixing all pilots
and the pulse budgets, uniformly over the ordinary opening rows. -/
theorem exists_unitController (hε : 0 < ε) (hM : 0 < M) (hρ : 0 < ρ)
    (hκ : 0 < κ) (hδ : 0 < δ) :
    ∃ P : UnitTable E install F ε M ρ κ δ,
      (∀ s, uses (P s).circle (StageParity.drive E.D 1)) ∧
      (∀ s u, Function.Commute ((P s).circle.B u) E.B.sign) ∧
      ∀ η > (0 : ℝ), ∀ᶠ r : ℕ in atTop, ∀ R > (0 : ℝ),
        Nonempty (UnitController E install F P R η r) := by
  obtain ⟨P, hUse, hSign, hDrive⟩ :=
    PresetTable.signed_circles E install F hε hM hρ hκ hδ
  refine ⟨P, hUse, hSign, fun η hη => ?_⟩
  obtain ⟨I, ξ, _, _, hHead⟩ := exists_preset_sharp_stock_centre_estimates F hε
    (fun s => (P s).circle) (fun s => (P s).trajectory) (Equipment.ordinaryRows (j := 0) E)
    (Equipment.ordinaryRows_compact (j := 0) E) (Equipment.ordinaryRows_norm (j := 0) E)
    E.a E.B E.b E.hx hη
  filter_upwards [hDrive, hHead] with r hBlock hBank
  intro R hR
  obtain ⟨modes, hModes, hMate⟩ := exists_installedDialModes_of_radius F r hR
  obtain ⟨T, hT⟩ := modes.ordinaryColumns E.a E.B E.b E.hx
  obtain ⟨B₀, hB₀, _, _, hDisjoint, _⟩ := modes.vacuumDialBank
  have hL : ∀ i, ladderAt T (LinearIsometryEquiv.refl ℂ x.H.E)
      (w.freeΦ (modeQ (clockAmp B₀ i))) (w.freeΦ (modeP (clockAmp B₀ i))) i := by
    simpa only [clockAmp, hB₀] using hT
  obtain ⟨B, D, hD, hSharp, _, _, hPulse⟩ :=
    hBank.2 modes T hT R hModes (fun s => (P s).commute_bank r B₀ hDisjoint T hL)
      (fun _ hQ => (DialList.ordinaryRows_commute (j := 0) E F B₀ hDisjoint T hL hQ).2)
  obtain ⟨d, hd, hb⟩ := hBlock B hSharp.sign
  choose τ hτ hPrep hCentre using hPulse
  exact ⟨⟨modes, hModes, hMate, T, hT, B, D, hD, hSharp, hBank.1, d, hd, hb, τ, hτ, hPrep,
    fun e => hCentre e d hd hb⟩⟩

end QG.Scalar.Measurements.Laboratory
