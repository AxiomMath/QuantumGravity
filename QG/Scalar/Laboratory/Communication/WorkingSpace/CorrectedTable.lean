import QG.Scalar.Laboratory.Communication.WorkingSpace.PhysicalTable
import QG.Scalar.Laboratory.Communication.Offers.StageCorrection
import QG.Scalar.Laboratory.Communication.WorkingSpace.PulsePresentation

/-! One corrected frame presents the installed state of every preset
using the same family of states that supplies the main installation. -/

noncomputable section

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel Boson Recognition Canonical.InstalledSupply Canonical.Timing
open ScalarModel.Lab (Program Means Step)
open AlignedReset

set_option autoImplicit false

/-- The literal state equality supplied by the installed table gives the
physical preparation on its chosen circle. -/
theorem AlignedReset.prepared_of_physicalState_eq {c : Constants} {x : Realized c} {w : Field x}
    {ι : Type} [Fintype ι] {A : OscFrame w ι} {j m order : ℕ} {ε S : ℝ}
    {U : StockBand A j ε} {F : Canonical.Spares.Frame U.D m}
    {y : Means ι} {g : List (Step ι)} {t : List (ℝ × ℝ)}
    {e : ℕ ≃ Occupations ι m U.r} {Z : Frame U F order} {C : Circle U.D S ε y g t}
    {hw : 0 < C.weight U.r} {s : Preset} {σ : State x.H}
    (h : σ = physicalState e Z C hw s) : Z.prepared C s σ := by
  rw [h]
  exact physicalState_prepared e Z C hw s

variable {c : Constants} {x : Realized c} {w₀ w : Field x} {k j : ℕ}
  {E₀ : Equipment w₀ 1 (linkCount k)} {install₀ : Program → State x.H}
  {M ρ κ δ R η : ℝ}

/-- Fix the scaled spare frame and the corrected physical frame once,
then take the installed table and its original unit presentation
simultaneously for all presets. -/
theorem UnitController.exists_correctedTable (H : SparePlan x (linkCount k))
    (E : Equipment w (physicalS j) (linkCount k)) (U : StockBand E.modes j (tolerance k))
    {F₀ : Canonical.Spares.Frame E₀.D H.m}
    {P : UnitTable E₀ install₀ F₀ (tolerance k) M ρ κ δ}
    (K : UnitController E₀ install₀ F₀ P R η U.r) (b : Budget k)
    (hFq : F₀.q = H.Q.q) (hFp : F₀.p = H.Q.p)
    (hD : E.D = ScaledSpares.stageOrdinary E₀ E) (hUD : U.D = E.D)
    (e : ℕ ≃ Occupations (StageIndex (linkCount k)) H.m U.r)
    (hJ : x.J E₀.B.vac = x.o)
    (hModes : U.modes = ScaledBank.bank E₀.B (PresetScale.unit_fock E₀) E.hS K.bank)
    (hB : U.B = QG.Scalar.Laboratory.LabTriangle.triangle) (hDrive : U.d = carry (E₀.B.scaling (physicalS j)) K.d)
    (hPacket : U.E = b.packet) (hUses : ∀ s, uses (P s).circle (StageParity.drive E₀.D 1))
    (hReady : H.CorrectedReady w b j) :
    ∃ F : Canonical.Spares.Frame U.D H.m,
      F.q = dilate (physicalS j) ∘ F₀.q ∧ F.p = dilate (physicalS j) ∘ F₀.p ∧
      Canonical.Spares.disjointClock F U.modes ∧
      ∃ Z : Frame U F (graphOrder k),
        Z.χ = QG.Scalar.Laboratory.lowCutoff x ∧ Z.clock = clockAmp U.modes ∧
        Z.q = dilate (physicalS j) ∘ referenceQ x (physicalS j) F₀.q ∧
        Z.p = dilate (physicalS j) ∘ referenceP x (physicalS j) F₀.q F₀.p ∧
        ∃ state : Preset → State x.H,
          ∀ s, InstalledPreset E K e Z state s ∧ K.Presented e w j U.E s (state s) := by
  obtain ⟨F, hq, hp, ⟨modes, hDial⟩, hDisjoint, hPresets⟩ :=
    UnitController.exists_installedTable E hD U hUD K hModes hB hDrive e hUses
  obtain ⟨Z, hχ, hClock, hZq, hZp⟩ := hReady E U F modes hPacket hDial
    (by simpa only [hFq] using hq) (by simpa only [hFp] using hp)
  have hQ : Z.q = dilate (physicalS j) ∘ referenceQ x (physicalS j) F₀.q := by
    simpa only [hFq] using hZq
  have hP : Z.p = dilate (physicalS j) ∘ referenceP x (physicalS j) F₀.q F₀.p := by
    simpa only [hFq, hFp] using hZp
  obtain ⟨state, hState⟩ := UnitController.exists_physicalTable E K e Z hPresets
  refine ⟨F, hq, hp, hDisjoint, Z, hχ, hClock, hQ, hP, state, fun s => ⟨hState s, ?_⟩⟩
  obtain ⟨C, _, hψ, _, _, _, _, _, _, _, _, hw, hEq⟩ := hState s
  rw [hEq]
  exact UnitController.presented_physicalState E U K hJ hModes Z hClock hQ hP e s C hw
    (congrFun (PresetTable.means_scale E (fun u => state (.inl u)) E₀ install₀) s) hψ

end QG.Scalar.Measurements.Laboratory
