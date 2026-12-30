import QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonCopyShapes
import QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonCopyResidual
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalOrderedFocusedRange

/-! Physical columns for arbitrary tensor sections of the original polygon
chart, followed by the application to the admitted signed copy waves. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical QG.Canonical.PolygonView
open QG.Canonical.BH.IdleLaw (Opening Live Feed polygonMeasure)
open scoped Classical ComplexConjugate

namespace QG.Scalar.Microscopic.PhysicalPolygonCopyColumns

open PhysicalPolygonRead (Coefficients IsOccupied orderedWave coordinatesOnly chart_factor_pos)
open PhysicalPolygonSlotGram (ColumnData)
open PhysicalPolygonOccupationScreen (Admitted)
open PhysicalPolygonPackedColumn (branch)
open PhysicalPolygonEmbedding (shiftedSectors orderedRaw orderedRaw_insert
  polygonSector polygonSector_read polygonCoefficient polygonCoefficient_insert
  polygon_factor_eq laboratoryWeight symmetricCarrier)
open PhysicalPolygonJointWave (selectedRealized selectedRealized_wave)
open PhysicalOrderedFocusedRange (Fibre LiteralOrdered)
open PhysicalPolygonResidualSupport (ClockFree Windows)
open PhysicalPackedCoefficientSynthesis (keyShape keyShape_memLp)
open private tensor_memLp from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPackedCoefficientSynthesis
open private late from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalStationaryOpening
open private packed_key_support regroup_preserving regroup from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalOrderedCoefficientMap
open private opening_geometry from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalOrderedCarrier
open private stationaryGeometry literal_exists sectionOf from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalOrderedFocusedRange
open private lab_ae_of_shell shiftedSectors_support support_occupied total_at
  from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonEmbeddingAssembly
open private allPermuted fockSections from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonEmbedding
open private rawBranch coordinates_qmp from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonLinearity

local notation "Slot" => QG.ScalarModel.BH.IdleLaw.Slot

set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x} {J : ℝ}
  {F : Barrier} {B : QG.Canonical.BH.System w f J F} {s : QG.ScalarModel.BH.IdleLaw.Setting}
  {P : Opening B s} {b : Radius} {price : Body.Calibration b}

private theorem occupied {z : Slot} {U : Coefficients P} {v : x.H.E}
    (h : ColumnData (Admitted P.polygonChart c) z U v) :
    IsOccupied P.polygonChart v := by
  intro N
  let V := sectionOf P
  have hs odd := shiftedSectors_support (fun n => h.ordered odd n) N
  filter_upwards [h.wave N, hs false, hs true] with k hk he ho σ hn
  rw [congrFun hk σ] at hn
  simp only [PhysicalPolygonPackedColumn.total, Pi.add_apply] at hn
  by_cases hz : shiftedSectors (branch P.polygonChart (selectedRealized x) z V false U) N k σ = 0
  · rw [hz, zero_add] at hn
    exact support_occupied (fun n _ _ => PhysicalPolygonOccupationScreen.occupied P.polygonChart c true n)
      (ho _ hn)
  · exact support_occupied (fun n _ _ => PhysicalPolygonOccupationScreen.occupied P.polygonChart c false n)
      (he _ hz)

private theorem ordered {z : Slot} {U : Coefficients P} {v : x.H.E}
    (h : ColumnData (Admitted P.polygonChart c) z U v)
    (hJ : ∀ odd, AEMeasurable (PhysicalPolygonRead.jacobianWeight P.polygonChart)
      ((rows P.frame.μ odd).restrict (P.polygonChart.domain odd)))
    (hTT : PhysicalPolygonOccupationScreen.ReadsTT P.polygonChart)
    (hBand : PhysicalPolygonOccupationScreen.ScalarClockBand P.polygonChart)
    (odd : Bool) (n : ℕ) :
    ∀ᵐ a ∂rows P.frame.μ odd, a ∈ P.polygonChart.domain odd →
    ∀ᵐ k : Shell n ∂volume, ∀ j τ,
      P.polygonChart.factor c odd n a •
        orderedWave odd n v (P.polygonChart.momenta a) k j τ =
      if P.polygonChart.armAt a.shape = arm z then
        P.polygonChart.profile odd a τ • x.F.wave n (U (coordinatesOnly a)) k j else 0 := by
  let A := P.polygonChart
  let V := sectionOf P
  let X := selectedRealized x
  let g := polygonCoefficient A c odd n (x := X) z (V U)
  let raw := rawBranch A X z V odd n U
  have hraw : PhysicalPolygonEmbedding.OrderedCarrier (Admitted A c odd n) raw := h.ordered odd n
  have hw := lab_ae_of_shell hJ (h.wave (16 + scalarCount odd + n))
  have ho := lab_ae_of_shell hJ (shiftedSectors_support (fun n => h.ordered (!odd) n)
    (16 + scalarCount odd + n))
  have hp := lab_ae_of_shell hJ (allPermuted hraw)
  have hr := polygonSector_read A c odd n hraw (hJ odd)
  filter_upwards [hw, ho, hp, hr] with a ha ho hp hr hd
  have hv := selectedRealized_wave x n (V U (coordinatesOnly a))
  filter_upwards [ha hd, ho hd, hp hd, hr hd, hv] with k hw ho hp hr hv j τ
  let p := insertMomenta c odd (A.momenta a) k
  let σ := insertSpins odd τ j
  obtain ⟨hAlign, hParity⟩ := PhysicalPolygonOccupationScreen.sample_screen A c hTT hBand hd k j τ
  have hz : shiftedSectors (branch A X z V (!odd) U) (16 + scalarCount odd + n) p σ = 0 :=
    not_ne_iff.mp fun hn => hParity (ho _ hn)
  have he : orderedWave odd n v (A.momenta a) k j τ = polygonSector A c odd n g p σ := by
    calc
      _ = PhysicalPolygonPackedColumn.total A X z V (16 + scalarCount odd + n) U p σ := congrFun hw σ
      _ = _ := total_at A X z V U odd n p σ hz
  have hg : g σ (a,k) = if A.armAt a.shape = arm z then
        A.profile odd a τ • x.F.wave n (U (coordinatesOnly a)) k j else 0 := by
    calc
      _ = if A.armAt a.shape = arm z then
          (A.profile odd a τ : ℂ) * X.F.wave n (V U (coordinatesOnly a)) k j else 0 :=
            polygonCoefficient_insert A (x := X) c odd n z (V U) a k τ j
      _ = _ := by rw [congrFun hv j]; rfl
  by_cases hAdmitted : Admitted A c odd n p σ
  · rw [he]
    exact (hr _ hAdmitted).trans hg
  · have hzero (π : Equiv.Perm (Fin (16 + scalarCount odd + n))) :
        raw (p ∘ π) (σ ∘ π) = 0 :=
      not_ne_iff.mp fun hn => hAdmitted (hAlign π ((hp π).1 _ hn))
    have hWave : polygonSector A c odd n g p σ = 0 := by
      change symmetricCarrier raw p σ = 0
      simp [symmetricCarrier, symmetrize, hzero]
    have hCoef : g σ (a,k) = 0 := by
      have h := hzero 1
      change orderedRaw A c odd n (g σ) p = 0 at h
      rw [orderedRaw_insert A c odd n hd] at h
      have hf := (chart_factor_pos (c := c) A hd n).ne'
      rw [polygon_factor_eq A c odd n hd] at hf
      exact (mul_eq_zero.mp h).resolve_left (inv_ne_zero (Complex.ofReal_ne_zero.mpr
        (mul_ne_zero_iff.mp hf).2))
    rw [he, hWave, ← hg, hCoef, smul_zero]

section Tensor

variable (P) (V : Mat3 × Space3 → x.H.E) (wave : ℝ → Shape41 → ℂ)

private def tensor (q : PhysicalPolygonRead.Base) : x.H.E := wave q.2.2.1 q.2.2.2 • V (q.1, q.2.1)

private theorem tensor_mem (hV : MemLp V 2 (P.frame.μ.prod volume))
    (hWave : MemLp (fun q : ℝ × Shape41 => wave q.1 q.2) 2 (volume.prod volume)) :
    MemLp (tensor V wave) 2 (polygonMeasure P.frame.μ) := by
  let : IsProbabilityMeasure P.frame.μ := P.frame.uniform.1
  exact (tensor_memLp hV hWave).comp_measurePreserving (regroup_preserving P)

private theorem tensor_place {z : Slot} {U : Coefficients P} {v : x.H.E}
    (hU : ⇑U =ᵐ[polygonMeasure P.frame.μ] tensor V wave)
    (hArm : ∀ᵐ q : ℝ × Shape41 ∂(volume.prod volume), wave q.1 q.2 ≠ 0 →
      P.polygonChart.armAt q.2 = arm z)
    (h : ColumnData (Admitted P.polygonChart c) z U v)
    (hJ : ∀ odd, AEMeasurable (PhysicalPolygonRead.jacobianWeight P.polygonChart)
      ((rows P.frame.μ odd).restrict (P.polygonChart.domain odd)))
    (hTT : PhysicalPolygonOccupationScreen.ReadsTT P.polygonChart)
    (hBand : PhysicalPolygonOccupationScreen.ScalarClockBand P.polygonChart) :
    EmissionSpace.Placed x P.polygonChart wave V v := by
  let : IsProbabilityMeasure P.frame.μ := P.frame.uniform.1
  refine ⟨occupied h, fun odd => ?_⟩
  have hUp := (coordinates_qmp (μ := P.frame.μ) odd).ae hU
  have hAp := (regroup_preserving P).quasiMeasurePreserving.ae ((Measure.quasiMeasurePreserving_snd
    (μ := P.frame.μ.prod (volume : Measure Space3))).ae hArm)
  have hAp' := (coordinates_qmp (μ := P.frame.μ) odd).ae hAp
  filter_upwards [hUp, hAp', ae_all_iff.mpr (ordered h hJ hTT hBand odd)] with a hU hA ha hd n
  have hh := (fockSections x).wave_smul n (wave a.energy a.shape) (V (a.frame,a.momentum))
  filter_upwards [ha n hd, hh] with k hk hh σ τ
  change P.polygonChart.factor c odd n a • orderedWave odd n v (P.polygonChart.momenta a) k σ τ = _
  change U (coordinatesOnly a) = wave a.energy a.shape • V (a.frame, a.momentum) at hU
  have hh' : x.F.wave n (wave a.energy a.shape • V (a.frame, a.momentum)) k σ =
      wave a.energy a.shape * x.F.wave n (V (a.frame, a.momentum)) k σ := congrFun hh σ
  rw [hk σ τ, hU, hh']
  by_cases hz : wave a.energy a.shape = 0
  · simp [hz]
  · exact ite_eq_left (show P.polygonChart.armAt a.shape = arm z from hA hz)

end Tensor

section Selected

variable (S : PhysicalStationaryOpening.Family B) (q : Live B)

local notation "O" => S.table.atKey q
local notation "Chain" => PhysicalPolygonCopyShapes.selected S q

private def copyOpening (k : ℕ) : Opening B q.val :=
  { O with polygonShapes := (Chain).shapes k }

private theorem slot_memLp (k : ℕ) (z : Slot) (e : PartnerFrame.Signs)
    (j : Fin (O).packed.n) (rev : Bool) :
    MemLp (fun y : ℝ × Shape41 => EmissionSpace.signed ((Chain).shapes k) (O).d z e j rev y.1 y.2)
      2 (volume.prod volume) := by
  have hkey := PhysicalOpeningContinuation.packed_key_memLp S.charts S.copy
    (late S.charts S.floor q) (S.atKey q) j
  cases rev
  · exact keyShape_memLp (copyOpening S q k) z e j hkey
  · have h := keyShape_memLp (copyOpening S q k) z (flipSpatial e) j hkey
    have hc : MemLp (fun y : ℝ × Shape41 => conj (keyShape (copyOpening S q k) z (flipSpatial e) j y.1 y.2))
        2 (volume.prod volume) := by
      apply h.congr_norm (Complex.continuous_conj.comp_aestronglyMeasurable h.aestronglyMeasurable)
      exact ae_of_all _ fun _ => (Complex.norm_conj _).symm
    refine hc.ae_eq (ae_of_all _ fun y => ?_)
    change conj (EmissionRadial.slotWave ((Chain).shapes k) (O).d z (flipSpatial e) j y.1 y.2) =
      conj (EmissionRadial.slotWave ((Chain).shapes k) (O).d z e j y.1 ((O).polygonChart.mirror y.2))
    rw [PhysicalPolygonCopyShapes.slotWave_mirror]

private theorem slot_fibre (k : ℕ) (z : Slot) (e : PartnerFrame.Signs)
    (j : Fin (O).packed.n) (rev : Bool) :
    ∀ᵐ y : ℝ × Shape41 ∂volume.prod volume,
      EmissionSpace.signed ((Chain).shapes k) (O).d z e j rev y.1 y.2 ≠ 0 →
      (O).polygonChart.armAt y.2 = arm z ∧ (O).polygonChart.hasCoordinates y.2 y.1 := by
  have hkey := packed_key_support S.charts S.copy (late S.charts S.floor q) (S.atKey q) j
  filter_upwards [(Measure.quasiMeasurePreserving_fst (ν := (volume : Measure Shape41))).ae hkey] with y h
  intro hn
  have claim (sgn : PartnerFrame.Signs) (he : keyShape (copyOpening S q k) z sgn j y.1 y.2 ≠ 0) :
      (O).polygonChart.armAt y.2 = arm z ∧ (O).polygonChart.hasCoordinates y.2 y.1 :=
    let h := PhysicalOrderedCoefficientMap.keyShape_signedSupport (copyOpening S q k) z sgn j y.1 y.2 h he
    ⟨h.1, h.2.2.2⟩
  cases rev
  · exact claim e hn
  · apply claim (flipSpatial e)
    intro hz
    apply hn
    change conj (EmissionRadial.slotWave ((Chain).shapes k) (O).d z e j y.1 ((O).polygonChart.mirror y.2)) = 0
    rw [PhysicalPolygonCopyShapes.slotWave_mirror,
      show EmissionRadial.slotWave ((Chain).shapes k) (O).d z (flipSpatial e) j y.1 y.2 = 0 from hz]
    simp

/-- Place every allowed tensor at the original chart and at any copy depth.
The accompanying physical column retains the exact coefficient class. -/
theorem exists_column (G : Feed price O) (hw : Windows q.val G.bodies.C)
    {V : Mat3 × Space3 → x.H.E}
    (hV : EmissionSpace.Residual x price q.val (O).frame.μ (O).initial (O).d.partner G.bodies.τ G.bodies.C V)
    (k : ℕ) (z : Slot) (e : PartnerFrame.Signs) (j : Fin (O).packed.n) (rev : Bool) :
    let wave := EmissionSpace.signed ((Chain).shapes k) (O).d z e j rev
    ∃ (U : Coefficients O) (v : x.H.E),
      (⇑U =ᵐ[polygonMeasure (O).frame.μ] fun y : PhysicalPolygonRead.Base =>
        wave y.2.2.1 y.2.2.2 • V (y.1, y.2.1)) ∧
      ColumnData (Admitted (O).polygonChart c) z U v ∧ EmissionSpace.Placed x (O).polygonChart wave V v := by
  let : IsProbabilityMeasure (O).frame.μ := (O).frame.uniform.1
  let wave := EmissionSpace.signed ((Chain).shapes k) (O).d z e j rev
  let h := tensor_mem O V wave hV.1 (slot_memLp S q k z e j rev)
  let U := h.toLp (tensor V wave)
  have hU : ⇑U =ᵐ[polygonMeasure (O).frame.μ] tensor V wave := h.coeFn_toLp
  have hy := (regroup_preserving O).quasiMeasurePreserving.ae
    ((Measure.quasiMeasurePreserving_snd (μ := (O).frame.μ.prod (volume : Measure Space3))).ae
      (slot_fibre S q k z e j rev))
  have hg := (Measure.quasiMeasurePreserving_fst (ν := (volume : Measure Space3).prod
    ((volume : Measure ℝ).prod (volume : Measure Shape41)))).ae (O).frame.uniform.2.1
  have hq := (regroup_preserving O).quasiMeasurePreserving.ae
    ((Measure.quasiMeasurePreserving_fst (ν := (volume : Measure ℝ).prod (volume : Measure Shape41))).ae hV.2)
  have hf : Fibre z U := by
    filter_upwards [hU, hy, hg, hq] with t ht hy hg hq hn
    rw [ht] at hn
    have hprod := smul_ne_zero_iff.mp (show wave t.2.2.1 t.2.2.2 • V (t.1,t.2.1) ≠ 0 from hn)
    have ⟨ha, hc⟩ := hy hprod.1
    have hP : ‖t.2.1‖ ≤ r q.val.1 ^ (3 / 4 : ℝ) := by
      by_contra hn
      apply hprod.2
      apply QG.Scalar.Scattering.wave_extensionality x.F
      intro n
      have hz := (fockSections x).wave_smul n (0 : ℂ) (V (t.1,t.2.1))
      filter_upwards [hq n, hz] with k hk hz
      funext σ
      have hzero : x.F.wave n (V (t.1,t.2.1)) k σ = 0 :=
        not_ne_iff.mp fun he => hn (hk σ he).1
      rw [hzero]
      simpa only [fockSections, zero_smul, Pi.zero_apply] using (congrFun hz σ).symm
    exact ⟨ha, hc _ hP _ hg⟩
  have hClock := (regroup_preserving O).quasiMeasurePreserving.ae
    ((Measure.quasiMeasurePreserving_fst (ν := (volume : Measure ℝ).prod (volume : Measure Shape41))).ae
      (PhysicalPolygonCopyResidual.clockFree hw hV))
  have hUClock : ∀ᵐ t ∂polygonMeasure (O).frame.μ, ClockFree x q.val (U t) := by
    filter_upwards [hU, hClock] with t ht hc
    change ClockFree x q.val (V (t.1, t.2.1)) at hc
    rw [ht]
    apply (PhysicalPolygonResidualSupport.clockFree_iff_fixed _).2
    rw [tensor, map_smul, (PhysicalPolygonResidualSupport.clockFree_iff_fixed _).1 hc]
  let H := stationaryGeometry S q
  obtain ⟨hPole, hSets, hJ⟩ := opening_geometry S.charts S.copy
    (late S.charts S.floor q) (S.atKey q)
  have ho (odd : Bool) (n : ℕ) : LiteralOrdered z U odd n :=
    PhysicalOrderedCarrier.orderedCarrier U z hf hUClock (S.scalarClockBand q)
      hPole (hSets z) odd n (hJ odd)
  obtain ⟨v, hv, hn⟩ := literal_exists H z U hf ho
  have hColumn : ColumnData (Admitted (O).polygonChart c) z U v :=
    ⟨hv, ho, hf, hSets z, by nlinarith only [hn, norm_nonneg v, norm_nonneg U]⟩
  exact ⟨U, v, hU, hColumn, tensor_place _ V wave hU
    ((slot_fibre S q k z e j rev).mono fun _ hh hn => (hh hn).1)
    hColumn hJ (S.readsTT q) (S.scalarClockBand q)⟩

/-- This supplies the entire canonical completeness clause on the selected
feed windows, without reducing its residual quantifier to feed-generated waves. -/
theorem complete (G : Feed price O) (hw : Windows q.val G.bodies.C) :
    ∀ V, EmissionSpace.Residual x price q.val (O).frame.μ (O).initial (O).d.partner G.bodies.τ G.bodies.C V →
    ∀ k z e j rev, ∃ v, EmissionSpace.Placed x (O).polygonChart
      (EmissionSpace.signed ((Chain).shapes k) (O).d z e j rev) V v := by
  intro V hV k z e j rev
  obtain ⟨_, v, _, _, hplaced⟩ := exists_column S q G hw hV k z e j rev
  exact ⟨v, hplaced⟩

end Selected

end QG.Scalar.Microscopic.PhysicalPolygonCopyColumns
