import QG.Scalar.Laboratory.Communication.WorkingSpace.PulsePresentation
import QG.Scalar.Laboratory.Communication.WorkingSpace.PulseEntrance
import QG.Scalar.Laboratory.Communication.WorkingSpace.PulseRate
import QG.Scalar.Laboratory.Communication.WorkingSpace.HighVacuum

/-! The entrance comparison and price on all presets of one controller.
The graph exponent precedes the required rate of norm comparison. -/

noncomputable section
open Filter Set
open scoped Classical ENNReal

namespace QG.Scalar.Measurements.Laboratory.UnitController
open ScalarModel Boson Canonical.InstalledSupply Canonical.Timing AlignedReset
open ScalarModel.Lab (Program Frequency packet)

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4000

variable {c : Constants} {x : Realized c} {w₀ : Field x} {n m r : ℕ}
  {E₀ : Equipment w₀ 1 n} {install₀ : Program → State x.H}
  {F₀ : Canonical.Spares.Frame E₀.D m} {ε M ρ κ δ R η : ℝ}
  {P : UnitTable E₀ install₀ F₀ ε M ρ κ δ}
  (K : UnitController E₀ install₀ F₀ P R η r)
  (e : ℕ ≃ Occupations (StageIndex n) m r) (w : Field x)
  (hJ : x.J E₀.B.vac = x.o)

include hJ

private theorem eventually_presetEntrance (s : Preset) (p : ℝ) (hp : 0 ≤ p) :
    ∃ D : ℕ, ∀ N : ℕ, ∀ᶠ j : ℕ in atTop,
      ∀ (E : Equipment w (physicalS j) n) (U : StockBand E.modes j ε)
        {F : Canonical.Spares.Frame U.D m} {order : ℕ} (_ : Frame U F order) (σ : State x.H),
        K.Presented e w j U.E s σ →
        FrameEstimate U.labels U.P (fun i X => packet U.E j X • (K.scaledPulse e j s).vec i)
          (rapidCost j (N+4)) →
        ColumnGraph x E₀.B p σ.vec (ENNReal.ofReal ((j : ℝ)^D)) ∧
        ColumnComparison U (-physicalS j) σ.vec
          (fun i X => packet U.E j X • (K.scaledPulse e j s).vec i) (rapidCost j N) := by
  let _ : Finite Preset := Fields.preset_finite
  let _ : Fintype (Clock r) := Fintype.ofFinite _
  let ι := Low (StageIndex n) m r
  let a (k : Frequency r) : ι → ℕ := Sum.elim 0 (QG.Scalar.Laboratory.occupiedClock (s, k) false)
  let z (k : Frequency r) := (P s).circle.initial k / ((P s).circle.weight r : ℂ)
  let y := PresetTable.means E₀ install₀ s
  let f := ∑ i, (-y i (-1)) • F₀.p (.inl i)
  let S := E₀.B
  have hAxes := ReferenceLabel.lowAxes F₀ K.bank (E₀.spare_weighted F₀) K.sharp.disjoint
  have hf := ReferenceLabel.pilot F₀ y (E₀.spare_weighted F₀)
  obtain ⟨l, hl⟩ := exists_nat_ge p
  obtain ⟨d, hv⟩ := BandReader.eventually_vacuum_jointGraph E₀.a S E₀.b E₀.hx w (priceDepth ι l)
  obtain ⟨D, hGraph⟩ := eventually_pulseGraph E₀.a S E₀.b E₀.hx w
    (q' := referenceLowQ F₀ K.bank) (p' := referenceLowP F₀ K.bank)
    (fun i => (hAxes i).1) (fun i => (hAxes i).2) hf a z l d
  obtain ⟨R', hRate, hDiff⟩ := eventually_pulseDifference E₀ w hJ
    (q' := referenceLowQ F₀ K.bank) (p' := referenceLowP F₀ K.bank)
    (fun i => (hAxes i).1) (fun i => (hAxes i).2) hf a z
  obtain ⟨Z, hZ, hL, hPulse⟩ := exists_ordinaryBlock E₀ install₀ F₀ K
  have hOrd : FreeLadders w _ _ Z := ⟨hZ,hL w⟩
  let u := pulseColumn Z a z (S.displacement f) x.o
  refine ⟨D, fun N => ?_⟩
  filter_upwards [hv, hGraph, hDiff, eventually_pulseEntrance S hRate e N,
    eventually_separatedBands x] with j hVac hPrice hError hIn hBand E U F order H σ hσ hFrame
  obtain ⟨T,hT⟩ := exists_bandReader S (PresetScale.unit_fock E₀) hBand
  obtain ⟨Z', hZ', hPriceEq, hCompareEq⟩ := hσ T hT
  have hV := hVac U.E T hT H.packets H.distinctPackets
  constructor
  · rw [hPriceEq]
    apply hPrice Z' hZ' _ _ e p ⟨hp, hl⟩
    rw [physicalSpectrum_graphBound_iff, x.J.symm_apply_apply]
    exact hV
  · have hτ : (K.scaledPulse e j s).vec =
        zeroExtendColumn e (fun b => S.scaling (physicalS j) (u b)) := by
      change (fun i => S.scaling (physicalS j) ((K.pulse e s).vec i)) = _
      rw [hPulse e s, zeroExtendColumn_dilate]
    exact hIn U hT _ _ (hError Z' Z hZ' hOrd) σ _ hCompareEq hτ hFrame

/-- The true high-packet graph and the rapid comparisons hold on a
common tail for all installed frames and all preset states with their
literal controller presentations. -/
theorem eventually_entrance (p : ℝ) (hp : 0 ≤ p) :
    ∃ D : ℕ, ∀ N : ℕ, ∀ᶠ j : ℕ in atTop,
      ∀ (E : Equipment w (physicalS j) n) (U : StockBand E.modes j ε)
        {F : Canonical.Spares.Frame U.D m} {order : ℕ} (_ : Frame U F order),
        CoveredFrames U (N+4) (K.scaledPulse e j) E.ordinaryRows →
        ∀ (s : Preset) (σ : State x.H), K.Presented e w j U.E s σ →
          ColumnGraph x E₀.B p σ.vec (ENNReal.ofReal ((j : ℝ)^D)) ∧
          ColumnComparison U (-physicalS j) σ.vec
            (fun i X => packet U.E j X • (K.scaledPulse e j s).vec i) (rapidCost j N) := by
  let _ : Finite Preset := Fields.preset_finite
  choose d hd using fun s => K.eventually_presetEntrance e w hJ s p hp
  obtain ⟨D, hD⟩ := (finite_range d).bddAbove
  refine ⟨D, fun N => ?_⟩
  filter_upwards [eventually_ge_atTop 1, eventually_all.mpr (fun s => hd s N)]
    with j hj h E U F order H hFrames s σ hσ
  obtain ⟨hGraph,hIn⟩ := h s E U H σ hσ (hFrames.entrance s)
  exact ⟨hGraph.enlarge (ENNReal.ofReal_le_ofReal (pow_le_pow_right₀
    (by exact_mod_cast hj) (hD (mem_range_self s)))), hIn⟩

end QG.Scalar.Measurements.Laboratory.UnitController
