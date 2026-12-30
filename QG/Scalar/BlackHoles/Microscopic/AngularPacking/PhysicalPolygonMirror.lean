import QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonGauge
import Mathlib.MeasureTheory.Function.Floor

/-! The two polygon charts under spatial reflection, with volume and
a global fixed-point-free extension for the canonical mirror map. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel.BH.IdleLaw
open scoped Classical Topology

namespace QG.Scalar.Microscopic.PhysicalPolygonMirror

open PhysicalPolygonGauge
open private centerLegs centerHead vec from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonGauge

private def stepAxis : Shape41 := Pi.single (1 : Fin 41) 1

private theorem stepAxis_zero : stepAxis 0 = 0 := by
  simp [stepAxis]

private theorem stepAxis_one : stepAxis 1 = 1 := Pi.single_eq_same _ _

private def evenSlice (y : Shape41) : Prop := Even ⌊y 1⌋

private theorem evenSlice_measurable : MeasurableSet {y | evenSlice y} := by
  have h : Measurable (fun y : Shape41 => ⌊y 1⌋) :=
    Int.measurable_floor.comp (measurable_pi_apply (1 : Fin 41))
  simpa only [preimage, mem_singleton_iff, Function.comp_apply, decide_eq_true_eq, evenSlice] using
    ((measurable_of_countable (fun k : ℤ => decide (Even k))).comp h) (measurableSet_singleton true)

private theorem hyperplane_measurable : MeasurableSet {y : Shape41 | y 0 = 0} :=
  (measurable_pi_apply 0) (measurableSet_singleton 0)

/-- The physical mirror is negation off the separating hyperplane. On the
hyperplane, neighbouring unit strips are paired by a translation. -/
def mirror (y : Shape41) : Shape41 :=
  if y 0 = 0 then if evenSlice y then y + stepAxis else y - stepAxis else -y

/-- The mirror and time-mate labels flip on all shape coordinates. -/
def isMirror (y : Shape41) : Bool :=
  if y 0 = 0 then decide (¬ evenSlice y) else decide (y 0 < 0)

private theorem evenSlice_add (y : Shape41) : evenSlice (y + stepAxis) ↔ ¬ evenSlice y := by
  rw [evenSlice, Pi.add_apply, stepAxis_one, Int.floor_add_one, even_add_one]
  exact Int.not_even_iff_odd.symm

private theorem evenSlice_sub (y : Shape41) : evenSlice (y - stepAxis) ↔ ¬ evenSlice y := by
  rw [evenSlice, Pi.sub_apply, stepAxis_one, Int.floor_sub_one, even_sub_one]
  exact Int.not_even_iff_odd.symm

theorem mirror_measurable : Measurable mirror := by
  unfold mirror
  exact Measurable.ite hyperplane_measurable
    (Measurable.ite evenSlice_measurable (measurable_id.add measurable_const)
      (measurable_id.sub measurable_const)) measurable_id.neg

theorem mirror_eq_neg {y : Shape41} (hy : y 0 ≠ 0) : mirror y = -y := ite_eq_right hy

theorem mirror_involutive : Function.Involutive mirror := by
  intro y
  by_cases hy : y 0 = 0
  · by_cases he : evenSlice y
    · have h0 : (y + stepAxis) 0 = 0 := by rw [Pi.add_apply, hy, stepAxis_zero, zero_add]
      have hh : mirror y = y + stepAxis := by simp only [mirror, ite_eq_left hy, ite_eq_left he]
      have hn : ¬ evenSlice (y + stepAxis) := mt (evenSlice_add y).mp (not_not.mpr he)
      rw [hh]
      simp only [mirror, ite_eq_left h0, ite_eq_right hn, add_sub_cancel_right]
    · have h0 : (y - stepAxis) 0 = 0 := by rw [Pi.sub_apply, hy, stepAxis_zero, sub_zero]
      have hh : mirror y = y - stepAxis := by simp only [mirror, ite_eq_left hy, ite_eq_right he]
      rw [hh]
      simp only [mirror, ite_eq_left h0, ite_eq_left ((evenSlice_sub y).mpr he), sub_add_cancel]
  · rw [mirror_eq_neg hy, mirror_eq_neg (by exact neg_ne_zero.mpr hy), neg_neg]

theorem isMirror_mirror (y : Shape41) : isMirror (mirror y) = !isMirror y := by
  by_cases hy : y 0 = 0
  · by_cases he : evenSlice y
    · have h0 : (y + stepAxis) 0 = 0 := by rw [Pi.add_apply, hy, stepAxis_zero, zero_add]
      have h : ¬ evenSlice (y + stepAxis) := mt (evenSlice_add y).mp (not_not.mpr he)
      simp [mirror, isMirror, hy, he, h0, h]
    · have h0 : (y - stepAxis) 0 = 0 := by rw [Pi.sub_apply, hy, stepAxis_zero, sub_zero]
      have h := (evenSlice_sub y).mpr he
      simp [mirror, isMirror, hy, he, h0, h]
  · rw [mirror_eq_neg hy]
    rcases lt_or_gt_of_ne hy with h | h
    · simp [isMirror, h, h.ne, not_lt_of_ge h.le]
    · simp [isMirror, h, h.ne', not_lt_of_ge h.le]

/-- On a pair of positive and reflected open patches, negation gives
the canonical spatial mirror with the original Lebesgue density. -/
def pairedPatch (U : Set Shape41) : Set Shape41 := U ∪ Neg.neg ⁻¹' U

theorem pairedPatch_open {U : Set Shape41} (hU : IsOpen U) : IsOpen (pairedPatch U) :=
  hU.union (hU.preimage continuous_neg)

private theorem pairedPatch_axis_ne {U : Set Shape41} (hU : ∀ y ∈ U, 0 < y 0)
    {y : Shape41} (hy : y ∈ pairedPatch U) : y 0 ≠ 0 := by
  rcases hy with hy | hy
  · exact (hU y hy).ne'
  · have h : 0 < -y 0 := hU (-y) hy
    exact (neg_pos.mp h).ne

theorem mirror_mapsTo {U : Set Shape41} (hp : ∀ y ∈ U, 0 < y 0) :
    MapsTo mirror (pairedPatch U) (pairedPatch U) := by
  intro y hy
  rw [mirror_eq_neg (pairedPatch_axis_ne hp hy)]
  rcases hy with hy | hy
  · exact Or.inr (by simpa only [mem_preimage, neg_neg] using hy)
  · exact Or.inl hy

theorem mirror_smooth {U : Set Shape41} (hp : ∀ y ∈ U, 0 < y 0) (n : ℕ) :
    ContDiffOn ℝ n mirror (pairedPatch U) :=
  contDiff_id.neg.contDiffOn.congr (fun _ hy => mirror_eq_neg (pairedPatch_axis_ne hp hy))

theorem mirror_volume {U : Set Shape41} (hU : IsOpen U) (hp : ∀ y ∈ U, 0 < y 0) :
    MeasurePreserving mirror (volume.restrict (pairedPatch U)) (volume.restrict (pairedPatch U)) := by
  have hm := (pairedPatch_open hU).measurableSet
  have h : Neg.neg ⁻¹' pairedPatch U = pairedPatch U := by
    ext y
    simp only [pairedPatch, mem_preimage, mem_union, neg_neg]
    exact or_comm
  have hN := (Measure.measurePreserving_neg (volume : Measure Shape41)).restrict_preimage hm
  rw [h] at hN
  refine ⟨mirror_measurable, ?_⟩
  exact (Measure.map_congr (ae_restrict_of_forall_mem hm
    (fun y hy => mirror_eq_neg (pairedPatch_axis_ne hp hy)))).trans hN.map_eq

/-- The unsigned coordinate used by the nonmirror gauge formula. -/
def unsigned (y : Shape41) : Shape41 := if isMirror y then mirror y else y

theorem unsigned_mirror (y : Shape41) : unsigned (mirror y) = unsigned y := by
  rw [unsigned, isMirror_mirror, unsigned]
  cases isMirror y <;> simp [mirror_involutive y]

/-- The signed normalized polygon on the two physical shape patches. -/
def shape (y : Shape41) : Order :=
  if isMirror y then -normalize (unsigned y) else normalize (unsigned y)

theorem shape_mirror (y : Shape41) : shape (mirror y) = -shape y := by
  rw [shape, isMirror_mirror, unsigned_mirror, shape]
  cases isMirror y <;> simp

/-- A concrete open patch in the positive half, cut from the nonempty
normalized gauge patch. -/
def positivePatch : Set Shape41 := patch ∩ {y | 0 < y 0}

theorem positivePatch_open : IsOpen positivePatch :=
  patch_open.inter (isOpen_lt continuous_const (continuous_apply 0))

theorem positivePatch_nonempty : positivePatch.Nonempty := by
  let z : Shape41 := PhysicalPolygonGauge.center
  have hc : z ∈ patch := center_mem_marginPatch
  have hc0 : z 0 = 0 := by
    change centerLegs (1 : Fin 15).castSucc 0 = 0
    rw [centerLegs, Fin.snoc_castSucc]
    rfl
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp patch_open z hc
  let y := z + (Pi.single 0 (ε / 2) : Shape41)
  refine ⟨y, hsub ?_, ?_⟩
  · rw [Metric.mem_ball, dist_eq_norm, show y - z = Pi.single 0 (ε / 2) by
      dsimp [y]; abel, Pi.norm_single, Real.norm_eq_abs, abs_of_pos (half_pos hε)]
    linarith
  · change 0 < y 0
    rw [show y 0 = z 0 + ε / 2 from by simp [y], hc0, zero_add]
    exact half_pos hε

/-- The mirror bit restores the signed coordinate from the unsigned patch. -/
def signed (b : Bool) (z : Shape41) : Shape41 := if b then mirror z else z

theorem isMirror_measurable : Measurable isMirror := by
  have hn : MeasurableSet {y : Shape41 | y 0 < 0} :=
    measurableSet_lt (measurable_pi_apply 0) measurable_const
  have hd {P : Shape41 → Prop} [DecidablePred P] (h : MeasurableSet {y | P y}) :
      Measurable (fun y => decide (P y)) := by
    have he : (fun y => decide (P y)) = fun y => if P y then true else false := by
      funext y
      by_cases hy : P y <;> simp [hy]
    rw [he]
    exact Measurable.ite h measurable_const measurable_const
  exact Measurable.ite hyperplane_measurable (hd evenSlice_measurable.compl) (hd hn)

theorem unsigned_measurable : Measurable unsigned :=
  Measurable.ite (isMirror_measurable (measurableSet_singleton true))
    mirror_measurable measurable_id

theorem shape_measurable : Measurable shape := by
  have h := continuous_normalize.measurable.comp unsigned_measurable
  exact Measurable.ite (isMirror_measurable (measurableSet_singleton true)) h.neg h

theorem signed_unsigned (y : Shape41) : signed (isMirror y) (unsigned y) = y := by
  cases h : isMirror y <;> simp [signed, unsigned, h, mirror_involutive y]

theorem isMirror_pos {y : Shape41} (hy : 0 < y 0) : isMirror y = false := by
  simp [isMirror, hy.ne', not_lt_of_ge hy.le]

theorem unsigned_pos {y : Shape41} (hy : 0 < y 0) : unsigned y = y := by
  simp [unsigned, isMirror_pos hy]

theorem signed_mem_paired {U : Set Shape41} (hp : ∀ y ∈ U, 0 < y 0)
    {z : Shape41} (hz : z ∈ U) (b : Bool) : signed b z ∈ pairedPatch U := by
  cases b
  · exact Or.inl hz
  · exact mirror_mapsTo hp (Or.inl hz)

theorem unsigned_mem {U : Set Shape41} (hp : ∀ y ∈ U, 0 < y 0) {y : Shape41}
    (hy : y ∈ pairedPatch U) : unsigned y ∈ U := by
  rcases hy with h | h
  · exact (unsigned_pos (hp y h)).symm ▸ h
  · change -y ∈ U at h
    have hneg : 0 < (-y) 0 := hp (-y) h
    have hy0 : y 0 ≠ 0 := (neg_pos.mp hneg).ne
    rw [← mirror_eq_neg hy0] at h hneg
    rwa [← unsigned_mirror y, unsigned_pos hneg]

theorem shape_closed (y : Shape41) : ∑ j, shape y j = 0 := by
  unfold shape
  cases isMirror y <;> simp [normalize_closed, Finset.sum_neg_distrib]

theorem shape_perimeter (y : Shape41) : ∑ j, ‖shape y j‖ = 1 := by
  unfold shape
  cases isMirror y <;> simp [normalize_perimeter]

theorem shape_continuousAt {y : Shape41} (hy : y 0 ≠ 0) : ContinuousAt shape y := by
  rcases lt_or_gt_of_ne hy with hn | hp
  · have hn' : ∀ᶠ z : Shape41 in 𝓝 y, z 0 < 0 :=
      (isOpen_lt (continuous_apply 0) continuous_const).mem_nhds hn
    apply (continuous_normalize.comp continuous_neg).neg.continuousAt.congr
    filter_upwards [hn'] with z hz
    have hsign : isMirror z = true := by simp [isMirror, hz.ne, hz]
    simp [Function.comp_def, shape, unsigned, hsign, mirror_eq_neg hz.ne]
  · have hp' : ∀ᶠ z : Shape41 in 𝓝 y, 0 < z 0 :=
      (isOpen_lt continuous_const (continuous_apply 0)).mem_nhds hp
    apply continuous_normalize.continuousAt.congr
    filter_upwards [hp'] with z hz
    simp [shape, isMirror_pos hz, unsigned_pos hz]

theorem shape_continuousOn {U : Set Shape41} (hp : ∀ y ∈ U, 0 < y 0) :
    ContinuousOn shape (pairedPatch U) :=
  fun _ hy => (shape_continuousAt (pairedPatch_axis_ne hp hy)).continuousWithinAt

end QG.Scalar.Microscopic.PhysicalPolygonMirror
