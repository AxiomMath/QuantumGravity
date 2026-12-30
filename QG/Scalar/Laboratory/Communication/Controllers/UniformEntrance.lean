import QG.Scalar.Laboratory.Communication.Controllers.ControllerEntrance
import QG.Scalar.Laboratory.Communication.Controllers.RetainBank
import QG.Scalar.Laboratory.Communication.Controllers.RetainEquipment
import QG.Scalar.Laboratory.Communication.Controllers.RetainRows
import QG.Scalar.Laboratory.Communication.Offers.StageDesign

/-! The unit pulse selects its entrance price and rapid comparison tails
before the later physical registration. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical ENNReal InnerProductSpace

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel Boson Canonical.InstalledSupply Canonical.Timing AlignedReset OccupationSeries
open ScalarModel.Lab (Program Frequency Envelopes packet)
open Scattering.RadialRegistration (base)

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

variable {c : Constants}

namespace Registration

variable (r : Registration c)

private def entranceUnitary : Unitary r.x.H (base c).H :=
  r.x.J.symm.trans (base c).J

private theorem entranceUnitary_apply (v : r.x.H.E) :
    r.entranceUnitary v = (base c).J (r.x.J.symm v) := rfl

private theorem entranceUnitary_chart (v : r.x.H.E) :
    r.entranceUnitary (r.x.J v) = (base c).J v := by
  rw [r.entranceUnitary_apply, LinearIsometryEquiv.symm_apply_apply]

private theorem entranceUnitary_vacuum {k : ℕ} (A : StageDesign (baseField c) k)
    (hJ : (base c).J A.E.B.vac = (base c).o) :
    r.entranceUnitary r.x.o = (base c).o := by
  have hAssigned : Assigned r.x r.factors :=
    (r.F.finalLaws.registeredAssignment r.p r.o
      (QG.Scalar.Integration.registeredFactors r.F r.p r.o) rfl rfl).1.2.2
  have hVac := Canonical.BH.assignedCutGround hAssigned
  have hF := PresetScale.unit_fock (r.equipment A.E)
  exact (congrArg (base c).J (hVac.trans (congrArg (fun F => F.o) hF))).trans hJ

private theorem entranceGraph {f : Amp} (hf : Amplitude f) {u y : r.x.H.E}
    (h : Graph (r.field.Φ f).operator u y) :
    Graph ((baseField c).Φ f).operator (r.entranceUnitary u) (r.entranceUnitary y) := by
  obtain ⟨u, rfl⟩ := r.x.J.surjective u
  obtain ⟨y, rfl⟩ := r.x.J.surjective y
  exact (r.entranceUnitary_chart u).symm ▸ (r.entranceUnitary_chart y).symm ▸
    (Fields.field_graph (base c) (lateShear c) completedSectors whiteBasis
      rfl (baseField c) hf Recognition.freqMeas u y).mp
      ((Fields.field_graph r.x (lateShear c) completedSectors whiteBasis
        rfl r.field hf Recognition.freqMeas u y).mpr h)

private theorem entranceWeyl (f : Amp) (v : r.x.H.E) :
    r.entranceUnitary (r.field.W f v) = (baseField c).W f (r.entranceUnitary v) := by
  let u : completedHilbert.E := r.x.J.symm v
  let Q := (lateShear c).W completedSectors whiteBasis f
  change (base c).J (r.x.J.symm (r.x.J (Q u))) =
    (base c).J (Q ((base c).J.symm ((base c).J u)))
  exact (congrArg (base c).J (r.x.J.symm_apply_apply (Q u))).trans
    (congrArg (fun t : completedHilbert.E => (base c).J (Q t)) ((base c).J.symm_apply_apply u)).symm

private def entranceColumns {ι : Type} (D : Columns r.x.H (ι → ℕ)) :
    Columns (base c).H (ι → ℕ) where
  rem := D.rem
  V i := r.entranceUnitary.toLinearIsometry.comp (D.V i)
  orthogonal i j hij u v := by
    change ⟪r.entranceUnitary (D.V i u), r.entranceUnitary (D.V j v)⟫_ℂ = 0
    rw [r.entranceUnitary.inner_map_map]
    exact D.orthogonal i j hij u v
  total := by
    let U := r.entranceUnitary
    have h : (⋃ i, range (fun v => U (D.V i v))) = U '' (⋃ i, range (D.V i)) := by
      rw [image_iUnion]
      congr 1
      funext i
      exact range_comp U (D.V i)
    change Dense ((Submodule.span ℂ (⋃ i, range (fun v => U (D.V i v)))) : Set (base c).H.E)
    rw [h]
    change Dense ((Submodule.span ℂ (U.toLinearMap '' (⋃ i, range (D.V i)))) : Set (base c).H.E)
    rw [← Submodule.map_span]
    exact U.surjective.denseRange.dense_image U.continuous D.total

private theorem entranceLadders {j : ℕ} {ι : Type} {q p : ι → Amp} {D : Columns r.x.H (ι → ℕ)}
    (h : PhysicalLadders r.field j q p D) :
    PhysicalLadders (baseField c) j q p (r.entranceColumns D) := by
  refine ⟨h.1, fun i b v => ?_⟩
  let up := Real.sqrt ((b i : ℝ) + 1) • r.entranceUnitary (D.V (changeNumber b i (b i + 1)) v)
  let down := Real.sqrt (b i : ℝ) • r.entranceUnitary (D.V (changeNumber b i (b i - 1)) v)
  change Graph ((baseField c).Φ (dilate (physicalS j) (q i))).operator (r.entranceUnitary (D.V b v))
      ((Real.sqrt 2)⁻¹ • (up + down)) ∧
    Graph ((baseField c).Φ (dilate (physicalS j) (p i))).operator (r.entranceUnitary (D.V b v))
      ((Complex.I / Real.sqrt 2) • (up - down))
  obtain ⟨hq, hp⟩ := h.2 i b v
  simpa only [up, down, Function.comp_apply, LinearIsometryEquiv.coe_refl, id_eq,
    ← Complex.coe_smul, map_smul, map_add, map_sub] using
    And.intro (r.entranceGraph (h.1.1 i).1 hq) (r.entranceGraph (h.1.1 i).2 hp)

private theorem entranceMatrix {ι : Type} (D : Columns r.x.H (ι → ℕ)) (a b : ι → ℕ)
    (v : r.x.H.E) :
    matrixUnit (r.entranceColumns D) a b (r.entranceUnitary v) =
      r.entranceUnitary (matrixUnit D a b v) := by
  have h : ((r.entranceColumns D).V b).toContinuousLinearMap.adjoint (r.entranceUnitary v) =
      (D.V b).toContinuousLinearMap.adjoint v := by
    apply ext_inner_left ℂ
    intro u
    change D.rem.E at u
    calc
      _ = ⟪r.entranceUnitary (D.V b u), r.entranceUnitary v⟫_ℂ :=
        ContinuousLinearMap.adjoint_inner_right ((r.entranceColumns D).V b).toContinuousLinearMap u _
      _ = ⟪D.V b u, v⟫_ℂ := r.entranceUnitary.inner_map_map _ _
      _ = _ := (ContinuousLinearMap.adjoint_inner_right (D.V b).toContinuousLinearMap u _).symm
  change r.entranceUnitary (D.V a (((r.entranceColumns D).V b).toContinuousLinearMap.adjoint
    (r.entranceUnitary v))) = r.entranceUnitary (D.V a ((D.V b).toContinuousLinearMap.adjoint v))
  rw [h]

private theorem entrancePulse {ι κ : Type} [Fintype κ] (D : Columns r.x.H (ι → ℕ))
    (a : κ → ι → ℕ) (z : κ → ℂ) (f : Amp) (v : r.x.H.E) (b : ι → ℕ) :
    r.entranceUnitary (pulseColumn D a z (r.field.W f) v b) =
      pulseColumn (r.entranceColumns D) a z ((baseField c).W f) (r.entranceUnitary v) b := by
  simp only [pulseColumn, map_sum, map_smul]
  apply Finset.sum_congr rfl
  intro k _
  rw [r.entranceWeyl, r.entranceMatrix]

private theorem entranceBandReader {j : ℕ} {S : Sectors (base c).H}
    {T : r.x.H.E →L[ℂ] FrameSpace r.x.H} (hT : BandReader r.x S j T) :
    BandReader (base c) S j T :=
  ⟨hT.bound, hT.coherent, fun D v => hT.selected (r.labels D) v⟩

private theorem entranceColumnGraph {S : Sectors (base c).H} {p : ℝ}
    {v : ℕ → r.x.H.E} {B : ℝ≥0∞}
    (h : ColumnGraph (base c) S p (r.entranceUnitary ∘ v) B) :
    ColumnGraph r.x S p v B := by
  obtain ⟨y, hy, hPrice⟩ := h
  refine ⟨y, fun i => ?_, hPrice⟩
  let t : (base c).H.E := r.x.J.symm (v i)
  have h := hy i
  change Graph _ ((base c).J.symm ((base c).J t)) (y i) at h
  exact (base c).J.symm_apply_apply t ▸ h

end Registration

/-- The registered presentation uses the unchanged means, Fourier coefficients,
occupation enumeration and reference modes of the elementary controller. -/
def StageDesign.Presents {k : ℕ} (A : StageDesign (baseField c) k) (r : Registration c)
    (j : ℕ) (E : Envelopes) (s : Preset) (σ : State r.x.H) : Prop :=
  let y := PresetTable.means A.E (fun _ => QG.Scalar.Laboratory.labSpareVacuumReset A.F) s
  let a (l : Frequency A.r) : Low (StageIndex (linkCount k)) A.H.m A.r → ℕ :=
    Sum.elim 0 (QG.Scalar.Laboratory.occupiedClock (s, l) false)
  let z (l : Frequency A.r) := (A.P s).circle.initial l / ((A.P s).circle.weight A.r : ℂ)
  let F := r.frame A.E A.F
  let B := r.bank A.K.bank
  let W := r.field.W (dilate (physicalS j) (referencePilot F y j))
  ∀ T, BandReader r.x A.E.B j T →
    ∃ D : Columns r.x.H (Low (StageIndex (linkCount k)) A.H.m A.r → ℕ),
      PhysicalLadders r.field j (referenceLowQ F B j) (referenceLowP F B j) D ∧
      σ.vec = zeroExtendColumn A.encoding (pulseColumn D a z W
        (r.x.J (T.adjoint ((packet_vector_memLp E j A.E.B.vac).toLp _)))) ∧
      σ.vec = zeroExtendColumn A.encoding
        (fun b => r.x.J (T.adjoint ((packet_vector_memLp E j
          (r.x.J.symm (pulseColumn D a z W r.x.o b))).toLp _)))

private theorem StageDesign.uniform_presetEntrance {k : ℕ} (A : StageDesign (baseField c) k)
    (hJ : (base c).J A.E.B.vac = (base c).o) (s : Preset) (p : ℝ) (hp : 0 ≤ p) :
    ∃ D : ℕ, ∀ N : ℕ, ∀ᶠ j : ℕ in atTop,
      ∀ (r : Registration c) (E : Equipment r.field (physicalS j) (linkCount k))
        (U : StockBand E.modes j (tolerance k))
        {F : Canonical.Spares.Frame U.D A.H.m} {order : ℕ} (_ : Frame U F order)
        (σ : State r.x.H),
        A.Presents r j U.E s σ →
        FrameEstimate U.labels U.P (fun i X => packet U.E j X • (A.K.scaledPulse A.encoding j s).vec i)
          (rapidCost j (N+4)) →
        ColumnGraph r.x A.E.B p σ.vec (ENNReal.ofReal ((j : ℝ)^D)) ∧
        ColumnComparison U (-physicalS j) σ.vec
          (fun i X => packet U.E j X • (A.K.scaledPulse A.encoding j s).vec i) (rapidCost j N) := by
  let _ : Finite Preset := Fields.preset_finite
  let _ : Fintype (Clock A.r) := Fintype.ofFinite _
  let ι := Low (StageIndex (linkCount k)) A.H.m A.r
  let a (l : Frequency A.r) : ι → ℕ := Sum.elim 0 (QG.Scalar.Laboratory.occupiedClock (s, l) false)
  let z (l : Frequency A.r) := (A.P s).circle.initial l / ((A.P s).circle.weight A.r : ℂ)
  let y := PresetTable.means A.E (fun _ => QG.Scalar.Laboratory.labSpareVacuumReset A.F) s
  let f := ∑ i, (-y i (-1)) • A.F.p (.inl i)
  let S := A.E.B
  let w := baseField c
  have hAxes := ReferenceLabel.lowAxes A.F A.K.bank (A.E.spare_weighted A.F) A.K.sharp.disjoint
  have hf := ReferenceLabel.pilot A.F y (A.E.spare_weighted A.F)
  obtain ⟨l, hl⟩ := exists_nat_ge p
  obtain ⟨d, hv⟩ := BandReader.eventually_vacuum_jointGraph A.E.a S A.E.b A.E.hx w (priceDepth ι l)
  obtain ⟨D, hGraph⟩ := eventually_pulseGraph A.E.a S A.E.b A.E.hx w
    (q' := referenceLowQ A.F A.K.bank) (p' := referenceLowP A.F A.K.bank)
    (fun i => (hAxes i).1) (fun i => (hAxes i).2) hf a z l d
  obtain ⟨R, hRate, hDiff⟩ := eventually_pulseDifference A.E w hJ
    (q' := referenceLowQ A.F A.K.bank) (p' := referenceLowP A.F A.K.bank)
    (fun i => (hAxes i).1) (fun i => (hAxes i).2) hf a z
  obtain ⟨Z, hZ, hL, hPulse⟩ := UnitController.exists_ordinaryBlock A.E _ A.F A.K
  have hOrd : FreeLadders w _ _ Z := ⟨hZ,hL w⟩
  let u := pulseColumn Z a z (S.displacement f) (base c).o
  refine ⟨D, fun N => ?_⟩
  filter_upwards [hv, hGraph, hDiff, uniform_pulseEntrance hRate A.encoding N,
    eventually_separatedBands (base c)] with j hVac hPrice hError hIn hBand r E U F order H σ hσ hFrame
  obtain ⟨T, hT⟩ := exists_bandReader (x := r.x) S (PresetScale.unit_fock (r.equipment A.E)) hBand
  obtain ⟨Z', hZ', hPriceEq, hCompareEq⟩ := hσ T hT
  let Z₀ := r.entranceColumns Z'
  have hZ₀ : PhysicalLadders w j (referenceLowQ A.F A.K.bank j)
      (referenceLowP A.F A.K.bank j) Z₀ := r.entranceLadders hZ'
  let v₀ : (base c).H.E := T.adjoint ((packet_vector_memLp U.E j S.vac).toLp _)
  let g := dilate (physicalS j) (referencePilot A.F y j)
  have hV := hVac U.E T (r.entranceBandReader hT) H.packets H.distinctPackets
  constructor
  · apply r.entranceColumnGraph
    have hEq : r.entranceUnitary ∘ σ.vec = zeroExtendColumn A.encoding
        (pulseColumn Z₀ a z (w.W g) ((base c).J v₀)) := by
      funext i
      change r.entranceUnitary (σ.vec i) = _
      rw [congrFun hPriceEq i]
      by_cases hi : A.encoding i ∘ Sum.inr = 0
      · simp only [zeroExtendColumn, ite_eq_left hi]
        exact (r.entrancePulse Z' a z g _ _).trans
          (congrArg (fun v => pulseColumn Z₀ a z (w.W g) v _) (r.entranceUnitary_chart v₀))
      · simp only [zeroExtendColumn, ite_eq_right hi, map_zero]
    rw [hEq]
    apply hPrice Z₀ hZ₀ _ _ A.encoding p ⟨hp, hl⟩
    apply (physicalSpectrum_graphBound_iff (base c) S _ _ _).mpr
    exact ((base c).J.symm_apply_apply v₀).symm ▸ hV
  · let v := pulseColumn Z' a z (r.field.W g) r.x.o
    let u' b := S.scaling (physicalS j) (u b)
    have hDifference (b : ι → ℕ) : ‖v b - r.x.J (u' b)‖ ≤ R j * decay b := by
      have hv' : r.entranceUnitary (v b) = pulseColumn Z₀ a z (w.W g) (base c).o b :=
        (r.entrancePulse Z' a z g r.x.o b).trans
          (congrArg (fun t => pulseColumn Z₀ a z (w.W g) t b) (r.entranceUnitary_vacuum A hJ))
      calc
        _ = ‖r.entranceUnitary (v b - r.x.J (u' b))‖ := (r.entranceUnitary.norm_map _).symm
        _ = ‖pulseColumn Z₀ a z (w.W g) (base c).o b - (base c).J (u' b)‖ := by
          rw [map_sub, hv']
          exact congrArg (fun t : (base c).H.E => ‖pulseColumn Z₀ a z (w.W g) (base c).o b - t‖)
            (r.entranceUnitary_chart (u' b))
        _ ≤ _ := hError Z₀ Z hZ₀ hOrd b
    have hτ : (A.K.scaledPulse A.encoding j s).vec = zeroExtendColumn A.encoding u' := by
      change (fun i => S.scaling (physicalS j) ((A.K.pulse A.encoding s).vec i)) = _
      rw [hPulse A.encoding s, zeroExtendColumn_dilate]
    exact hIn U hT v u' hDifference σ (A.K.scaledPulse A.encoding j s) hCompareEq hτ hFrame

/-- One pre-registration exponent and one tail per error order suffice
for the registered entrance on all presets of the elementary design. -/
theorem StageDesign.uniform_entrance {k : ℕ} (A : StageDesign (baseField c) k)
    (hJ : (base c).J A.E.B.vac = (base c).o) (p : ℝ) (hp : 0 ≤ p) :
    ∃ D : ℕ, ∀ N : ℕ, ∀ᶠ j : ℕ in atTop,
      ∀ (r : Registration c) (E : Equipment r.field (physicalS j) (linkCount k))
        (U : StockBand E.modes j (tolerance k))
        {F : Canonical.Spares.Frame U.D A.H.m} {order : ℕ} (_ : Frame U F order),
        CoveredFrames U (N+4) (A.K.scaledPulse A.encoding j) E.ordinaryRows →
        ∀ (s : Preset) (σ : State r.x.H), A.Presents r j U.E s σ →
          ColumnGraph r.x A.E.B p σ.vec (ENNReal.ofReal ((j : ℝ)^D)) ∧
          ColumnComparison U (-physicalS j) σ.vec
            (fun i X => packet U.E j X • (A.K.scaledPulse A.encoding j s).vec i) (rapidCost j N) := by
  let _ : Finite Preset := Fields.preset_finite
  choose d hd using fun s => A.uniform_presetEntrance hJ s p hp
  obtain ⟨D, hD⟩ := (finite_range d).bddAbove
  refine ⟨D, fun N => ?_⟩
  filter_upwards [eventually_ge_atTop 1, eventually_all.mpr (fun s => hd s N)]
    with j hj h r E U F order H hFrames s σ hσ
  obtain ⟨hGraph, hIn⟩ := h s r E U H σ hσ (hFrames.entrance s)
  exact ⟨hGraph.enlarge (ENNReal.ofReal_le_ofReal (pow_le_pow_right₀
    (by exact_mod_cast hj) (hD (mem_range_self s)))), hIn⟩

end QG.Scalar.Measurements.Laboratory
