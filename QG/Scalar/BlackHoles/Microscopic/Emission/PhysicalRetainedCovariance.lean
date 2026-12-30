import QG.Scalar.BlackHoles.Microscopic.Emission.PhysicalRetainedTransfer
import QG.Scalar.BlackHoles.Binding.Occupation.ReachedTranslatedOrbit
import QG.Scalar.BlackHoles.Binding.Occupation.ReachedOriginalAdvance
import QG.Scalar.BlackHoles.Binding.Receipts.ReservedLines
import QG.Scalar.BlackHoles.Microscopic.Clocks.ClockLabelLaw

/-! Exact whole-age key covariance of the canonical translated comparison. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Recognition
open QG.ScalarModel.BH hiding LineFibre analysed bandProject blockVector
open QG.Canonical.BH (LineFibre analysed bandProject blockVector origin startTime)
open QG.Canonical.BH.IdleLaw
  (Chart Link Live Placement Sorted Table originalProjection recover translated)
open QG.Scalar.Records
open scoped Classical

namespace QG.Scalar.Microscopic.PhysicalCutCenter

open private analysed_lineFibre_congr from QG.Scalar.BlackHoles.Microscopic.Clocks.ClockLabelLaw
open private analysed_ageShift from QG.Scalar.BlackHoles.Binding.Occupation.ReachedOriginalAdvance
open private translated_eq translated_is_late from QG.Scalar.BlackHoles.Binding.Occupation.ReachedTranslatedOrbit
open private band_commutes_phase from QG.Scalar.BlackHoles.Binding.Receipts.ReservedLines
open private bandProject_projection from QG.Scalar.BlackHoles.Binding.Occupation.ReachedAppliedAssembly
open private lineFibre_pull_left from QG.Scalar.BlackHoles.Records.Release.ReleasedLowMass
open private lineFibre_right_position from QG.Scalar.BlackHoles.Records.Release.ReleasedShiftTail
open private incidentAnalysed_band from QG.Scalar.BlackHoles.Barriers.Apertures.IncidentReturnCoordinates

variable {F : Barrier} {c : Constants} {x : Realized c} {f : Factors x} {v : Field x}
  {J : ℝ} {B : QG.Canonical.BH.System v f J F}
  {i : Bool} {R : ℝ} {r₀ : Radius} {p : Body.Calibration r₀}
  {Y : Body.Assignment f p} {T : Table B} {D : Placement Y T}
  {Occ : QG.Canonical.BH.Occupation B} {h : R ≥ Occ.first} {L : Chart D} {N : Link D L}

local notation "key" => QG.ScalarModel.BH.IdleLaw.key
local notation "lateInput" => QG.ScalarModel.BH.IdleLaw.lateInput

private theorem liveKey_read (a : Live B) (t : ℝ) (w : x.H.E) {g : ℝ → x.H.E}
    (hg : LineFibre B.clock a.val.1 (blockVector B.clock a.val.1 w) g) :
    (B.Y.μ t w).real (key ⁻¹' {a.val}) =
      ∫ q in {q | 3 * Δ B.clock.s a.val.1 < clockSpeed B.clock.s a.val.1 * q},
        ‖analysed B.clock B.Y.Z a.val.1 a.val.2.1 a.val.2.2 g q‖ ^ 2 := by
  let j := a.val.1
  have hj : B.clock.s.floor ≤ j := a.property.1.1
  have ha : 0 < a.val.2.1 := (mul_pos (by norm_num : (0:ℝ) < 0.45)
    (by unfold r; positivity)).trans_le a.property.2.1.1
  obtain ⟨g', hg', hLaw⟩ := (B.Y.actualLaw t w).2.2.2 j hj
  obtain ⟨n, hn⟩ := a.property.2.2.2.2.2
  have hfrac : ∃ n : ℕ, a.val.2.2 = n * B.clock.s.ζ j ∧ a.val.2.2 ≤ 1/8 :=
    ⟨n, hn, a.property.1.2.2.2⟩
  have he := hLaw a.val.2.1 ha a.property.2.2.2.2.1 a.val.2.2 hfrac univ MeasurableSet.univ
  simp only [mem_univ, and_true, true_and] at he
  rw [show key ⁻¹' ({a.val} : Set IdleLaw.Setting) =
      {l : Tag | l.1 = j ∧ BH.total l = a.val.2.1 ∧ l.2.2.1 = a.val.2.2} by
    ext l
    change (l.1, BH.total l, l.2.2.1) = a.val ↔ _
    exact ⟨fun e => ⟨congrArg Prod.fst e, congrArg (fun p => p.2.1) e,
      congrArg (fun p => p.2.2) e⟩, fun ⟨e, e', e''⟩ => Prod.ext e (Prod.ext e' e'')⟩, he]
  apply integral_congr_ae
  filter_upwards [(analysed_lineFibre_congr B (QG.Scalar.Binding.lineFibre_unique B.clock j hg' hg)
    a.val.2.1 a.val.2.2).filter_mono ae_restrict_le] with q hq
  rw [hq]

/-- The native advance preserves the exact original live-key mass when
the clock test is on the whole age fiber. -/
theorem visit_translated_slice_eq (L : Chart D) (a : Live B) (ha : active R a.val.1)
    (t : ℝ) (ht : startTime B R ≤ t) :
    ‖visitPositiveSlice L a (translated Occ i h a.val.1 t (ket 0))‖ ^ 2 =
      ‖(D.sigma a.val.1).P (visitKeyEvent a)
        (L.initial a.val.1 (lateInput f (visitBareLaunch Occ i h)))‖ ^ 2 := by
  let j := a.val.1
  let t₀ := startTime B R
  let s := t - t₀
  let speed := clockSpeed B.clock.s j
  let E : Set ℝ := Ioi (3 * Δ B.clock.s j)
  let A : Set ℝ := {u | 3 * Δ B.clock.s j < speed * u}
  let P := bandProject B.clock.data j
  let C := B.clock.data.C.bounded (forward 1 s)
  let row := releaseAdvance B j s (releaseActivationRow B Occ i R h j (ket 0))
  let w := (f.regular.trans f.particle) (B.clock.put j row)
  have hj : B.clock.s.floor ≤ j := a.property.1.1
  have hs : 0 ≤ s := sub_nonneg.mpr ht
  have hspeed : 0 ≤ speed := (release_clockSpeed_bounds B j).1.le
  obtain ⟨g, hg, hcut⟩ := releaseActivationRow_lineFibre B Occ i R h j hj 0
  let gCut := E.indicator (fun q => P (g q))
  let z (q : ℝ) := C (gCut (q - speed * s))
  have hz : LineFibre B.clock j row z := releaseAdvance_lineFibre B j s hcut
  have hblock : blockVector B.clock j w = row := by
    simp only [w, blockVector, LinearIsometryEquiv.symm_apply_apply, adjointIso]
  have hz' : LineFibre B.clock j (blockVector B.clock j w) z := hblock.symm ▸ hz
  have hleft (q : ℝ) : P (z q) = z q := by
    change P (C (gCut (q - speed * s))) = C (gCut (q - speed * s))
    have hPC : Commute P C := band_commutes_phase (B := B) j s
    rw [show P (C (gCut (q - speed * s))) = C (P (gCut (q - speed * s))) from
      DFunLike.congr_fun hPC.eq _]
    by_cases hq : q - speed * s ∈ E
    · rw [show gCut (q - speed * s) = P (g (q - speed * s)) from indicator_of_mem hq _]
      exact congrArg C (DFunLike.congr_fun (bandProject_projection (B := B) j).isIdempotentElem.eq _)
    · rw [show gCut (q - speed * s) = 0 from indicator_of_notMem hq _, map_zero]
  have hright : E.indicator z = z := by
    funext q
    by_cases hq : q ∈ E
    · exact indicator_of_mem hq _
    · have hn : q - speed * s ∉ E := fun hp =>
        hq (lt_of_lt_of_le hp (sub_le_self _ (mul_nonneg hspeed hs)))
      rw [indicator_of_notMem hq, show z q = C (gCut (q - speed * s)) from rfl]
      rw [show gCut (q - speed * s) = 0 from indicator_of_notMem hn _, map_zero]
  have hrow : originalProjection B j row = row := by
    have hzCut := lineFibre_right_position j (lineFibre_pull_left B j hz P)
      (measurableSet_Ioi : MeasurableSet E)
    have hpoint : (fun q => P (z q)) = z := funext hleft
    rw [hpoint, hright] at hzCut
    obtain ⟨U, hU⟩ := exists_releaseLineUnitary B.clock j
    exact U.injective (((hU _ _ hzCut.1).mp hzCut).trans ((hU _ _ hz.1).mp hz).symm)
  have hinit : L.initial j (lateInput f w) = translated Occ i h j t (ket 0) := by
    rw [L.source j hj, recover, hrow, translated_eq B Occ i R h j ha]
  have hpos : L.positive j (translated Occ i h j t (ket 0)) = translated Occ i h j t (ket 0) := by
    rw [← hinit]
    exact DFunLike.congr_fun (L.summand j).2.1 _
  have hQ := translated_is_late B D Occ i R h j hj ha t ht 0
  rw [visitPositiveSlice, show a.val.1 = j from rfl, hQ, hpos, ← hinit,
    visit_launch_slice_eq L hj t, visit_launch_slice_eq L hj t₀,
    liveKey_read a t w hz', liveKey_read a t₀ (visitBareLaunch Occ i h) hg]
  have hA : MeasurableSet A := measurableSet_lt measurable_const (measurable_const.mul measurable_id)
  rw [← integral_indicator hA, ← integral_indicator hA]
  let before (u : ℝ) := ‖analysed B.clock B.Y.Z j a.val.2.1 a.val.2.2 g u‖ ^ 2
  rw [← integral_sub_right_eq_self (μ := volume) (A.indicator before) s]
  apply integral_congr_ae
  apply ae_of_all
  intro q
  change A.indicator (fun u => ‖analysed B.clock B.Y.Z j a.val.2.1 a.val.2.2 z u‖ ^ 2) q =
    A.indicator before (q - s)
  have hcov : analysed B.clock B.Y.Z j a.val.2.1 a.val.2.2 z q =
      analysed B.clock B.Y.Z j a.val.2.1 a.val.2.2 gCut (q - s) :=
    analysed_ageShift j _ _ q s gCut
  by_cases hgood : q - s ∈ A
  · have hlate : q ∈ A :=
      lt_of_lt_of_le hgood (mul_le_mul_of_nonneg_left (sub_le_self _ hs) hspeed)
    rw [indicator_of_mem hlate, indicator_of_mem hgood, hcov]
    change ‖analysed B.clock B.Y.Z j a.val.2.1 a.val.2.2 gCut (q - s)‖ ^ 2 = before (q - s)
    have hg' : speed * (q - s) ∈ E := hgood
    have hc : analysed B.clock B.Y.Z j a.val.2.1 a.val.2.2 gCut (q - s) =
        analysed B.clock B.Y.Z j a.val.2.1 a.val.2.2 (fun r => P (g r)) (q - s) := by
      simp only [analysed, show gCut (clockSpeed B.clock.s j * (q - s)) =
        P (g (clockSpeed B.clock.s j * (q - s))) from indicator_of_mem hg' _]
    rw [hc, incidentAnalysed_band]
  · rw [indicator_of_notMem hgood]
    by_cases hlate : q ∈ A
    · rw [indicator_of_mem hlate, hcov]
      have hg' : speed * (q - s) ∉ E := hgood
      simp only [analysed, show gCut (clockSpeed B.clock.s j * (q - s)) = 0 from indicator_of_notMem hg' _,
        map_zero, smul_zero, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]
    · exact indicator_of_notMem hlate _

/-- On the original settings the translated comparison has zero leakage
in the whole-age key weights. -/
theorem visitTranslatedWeight_eq_launch (Z : Sorted N Occ i h) (K : Finset (Live B))
    (hK : K ⊆ Z.settings) (ht : startTime B R ≤ Z.col) :
    visitTranslatedWeight Z K = visitLaunchWeight L Occ i h K :=
  Finset.sum_congr rfl fun a ha => visit_translated_slice_eq L a (Z.active a (hK ha)).2.1 Z.col ht

end QG.Scalar.Microscopic.PhysicalCutCenter
