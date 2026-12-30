import QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonOrientationMeasure
import QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonMirror
import QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonRadialJacobian

/-! Cartesian volume in the two perimeter-one polygon charts. -/

noncomputable section

open Set MeasureTheory QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical.PolygonView QG.Scalar.Binding
open scoped Classical ENNReal Matrix Topology

namespace QG.Scalar.Microscopic.PhysicalPolygonCentredMeasure

open PhysicalPolygonOrientationMeasure
open PhysicalPolygonGauge (head perimeter normalize)
open PhysicalPolygonMirror (positivePatch pairedPatch unsigned isMirror signed shape)
open PhysicalPolygonFrame (centered signCorrect)
open PhysicalPolygonRadialJacobian (normalizedDensity radiusScale)
open private asRotation asRotation_apply rotate_eq axes_smul axes_rotate axes_body rotate_axis
  from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonFrame
open private vacancyAxes from QG.Scalar.BlackHoles.Binding.Vacancies.VacancyRotationFrame
open private vec vec_coord from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonGauge

abbrev Input := (Mat3 × Shape41) × ℝ

/-- Proper-frame probability Haar regarded as a measure on all ambient matrices. -/
def frameMeasure : Measure Mat3 :=
  Measure.map (Subtype.val : VacancySO3 → Mat3) vacancySO3Haar

instance frameMeasure_probability : IsProbabilityMeasure frameMeasure where
  measure_univ := by
    rw [frameMeasure, Measure.map_apply measurable_subtype_coe MeasurableSet.univ, preimage_univ]
    exact measure_univ

/-- Close the last leg with the negative of the sum of the first fifteen. -/
def close (p : FreeLegs) : Order := Fin.snoc p (-∑ j, p j)

theorem close_measurable : Measurable close := by
  apply Measurable.of_eval
  intro j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp only [close, Fin.snoc_last]
    fun_prop
  · simp only [close, Fin.snoc_castSucc]
    exact measurable_pi_apply i

private theorem complete {k : Order} (hk : ∑ j, k j = 0) :
    close (fun j : Fin 15 => k j.castSucc) = k := by
  funext j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · rw [close, Fin.snoc_last]
    rw [Fin.sum_univ_castSucc] at hk
    exact (eq_neg_of_add_eq_zero_right hk).symm
  · exact Fin.snoc_castSucc _ _ i

private theorem centered_closed (g : Mat3) (t : ℝ) {y : Order} (h : ∑ j, y j = 0) :
    ∑ j, centered g t y j = 0 := by
  change (∑ j, t • g.toEuclideanLin (y j)) = 0
  rw [← Finset.smul_sum, ← map_sum, h, map_zero, smul_zero]

/-- Keep the first fifteen legs of the ordered centred polygon. -/
def legs (a : Input) : FreeLegs :=
  fun j => centered a.1.1 a.2 (shape a.1.2) j.castSucc

private def branchLegs (b : Bool) (a : Input) : FreeLegs :=
  fun j => centered a.1.1 a.2 (signCorrect b (normalize a.1.2)) j.castSucc

private theorem centered_measurable {Y : Type*} [MeasurableSpace Y]
    {G : Y → Mat3} {ρ : Y → ℝ} {y : Y → Order}
    (hG : Measurable G) (hρ : Measurable ρ) (hy : Measurable y) :
    Measurable (fun a => fun j : Fin 15 => centered (G a) (ρ a) (y a) j.castSucc) := by
  apply Measurable.of_eval
  intro j
  have hj := (measurable_pi_apply j.castSucc).comp hy
  have hmul : Measurable (fun a => (G a).mulVec (y a j.castSucc)) := by
    apply Measurable.of_eval
    intro i
    unfold Matrix.mulVec dotProduct
    apply Finset.measurable_sum
    intro k _
    have hGi := (measurable_pi_apply k).comp ((measurable_pi_apply i).comp hG)
    have hyj := (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) k).measurable.comp hj
    exact hGi.mul hyj
  exact hρ.smul ((PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).measurable.comp hmul)

theorem legs_measurable : Measurable legs :=
  centered_measurable measurable_fst.fst measurable_snd
    (PhysicalPolygonMirror.shape_measurable.comp measurable_fst.snd)

private theorem branchLegs_measurable (b : Bool) : Measurable (branchLegs b) := by
  have h := PhysicalPolygonGauge.continuous_normalize.measurable.comp
    (measurable_fst.snd : Measurable (fun a : Input => a.1.2))
  apply centered_measurable measurable_fst.fst measurable_snd
  cases b
  · exact h
  · exact h.neg

/-- Lebesgue coordinates, with the scale restricted to the positive ray. -/
def baseMeasure (U : Set Shape41) : Measure Input :=
  (frameMeasure.prod ((volume : Measure Shape41).restrict U)).prod
    (volume.restrict (Ioi (0 : ℝ)))

/-- Density of the signed shape after changing radius to perimeter. -/
def density (z : Shape41) : ℝ :=
  normalizedDensity (perimeter (unsigned z)) (orientationDensity (unsigned z))

theorem density_eq (z : Shape41) :
    density z = orientationDensity (unsigned z) / (perimeter (unsigned z)) ^ (45 : ℕ) := by
  rw [density, normalizedDensity, zpow_neg, zpow_ofNat, div_eq_mul_inv]

private def unsignedDensity (z : Shape41) : ℝ :=
  normalizedDensity (perimeter z) (orientationDensity z)

private theorem perimeter_measurable : Measurable perimeter :=
  Finset.measurable_sum _ fun j _ =>
    ((continuous_apply j).comp (PhysicalPolygonGauge.contDiff_raw 0).continuous).measurable.norm

private theorem orientationDensity_measurable : Measurable orientationDensity := by
  unfold orientationDensity
  fun_prop

private theorem unsignedDensity_measurable : Measurable unsignedDensity := by
  unfold unsignedDensity normalizedDensity
  simp only [zpow_neg]
  exact orientationDensity_measurable.mul (perimeter_measurable.pow_const 45).inv

theorem density_measurable : Measurable density :=
  unsignedDensity_measurable.comp PhysicalPolygonMirror.unsigned_measurable

theorem density_pos {U : Set Shape41} (hU : U ⊆ positivePatch) {z : Shape41}
    (hz : z ∈ pairedPatch U) : 0 < density z := by
  have hu := PhysicalPolygonMirror.unsigned_mem (fun u hu => (hU hu).2) hz
  unfold density normalizedDensity
  exact mul_pos (orientationDensity_pos (perpendicular_pos (hU hu).1))
    (zpow_pos (PhysicalPolygonGauge.perimeter_pos _) _)

/-- Weighted proper-frame chart measure on both signed shapes. -/
def chartMeasure (U : Set Shape41) : Measure Input :=
  (baseMeasure (pairedPatch U)).withDensity
    (fun a => ENNReal.ofReal (density a.1.2 * a.2 ^ 44))

private def unsignedMeasure (U : Set Shape41) : Measure Input :=
  (baseMeasure U).withDensity (fun a => ENNReal.ofReal (unsignedDensity a.1.2 * a.2 ^ 44))

private theorem map_weight {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {μ : Measure A} {ν : Measure B} {f : A → B} (hf : MeasurePreserving f μ ν)
    {w : B → ℝ≥0∞} (hw : Measurable w) :
    Measure.map f (μ.withDensity (w ∘ f)) = ν.withDensity w := by
  refine Measure.ext_of_lintegral _ fun u hu => ?_
  rw [lintegral_map hu hf.measurable]
  change (∫⁻ a, (u ∘ f) a ∂μ.withDensity (w ∘ f)) = ∫⁻ b, u b ∂ν.withDensity w
  rw [lintegral_withDensity_eq_lintegral_mul _ (hw.comp hf.measurable) (hu.comp hf.measurable),
    lintegral_withDensity_eq_lintegral_mul _ hw hu]
  exact hf.lintegral_comp (hw.mul hu)

private def reorder (a : RawInput) : Input := ((a.1.val, a.2.2), a.2.1)

private theorem reorder_preserving :
    MeasurePreserving reorder
      (vacancySO3Haar.prod ((volume.restrict (Ioi (0 : ℝ))).prod (volume : Measure Shape41)))
      ((frameMeasure.prod (volume : Measure Shape41)).prod (volume.restrict (Ioi (0 : ℝ)))) := by
  let p := volume.restrict (Ioi (0 : ℝ))
  have hval : MeasurePreserving (Subtype.val : VacancySO3 → Mat3) vacancySO3Haar frameMeasure :=
    ⟨measurable_subtype_coe, rfl⟩
  exact ((measurePreserving_prodAssoc frameMeasure (volume : Measure Shape41) p).symm).comp
    (hval.prod (Measure.measurePreserving_swap (μ := p) (ν := (volume : Measure Shape41))))

private def rescale (a : RawInput) : Input :=
  radiusScale (fun x : Mat3 × Shape41 => perimeter x.2) (reorder a)

private theorem rescale_measurable : Measurable rescale :=
  (PhysicalPolygonRadialJacobian.radiusScale_measurable
    (perimeter_measurable.comp measurable_snd)).comp reorder_preserving.measurable

private theorem rescale_map : Measure.map rescale rawMeasure = unsignedMeasure univ := by
  have hW : Measurable (fun a : Input => ENNReal.ofReal (orientationDensity a.1.2 * a.2 ^ 44)) :=
    ENNReal.measurable_ofReal.comp
      ((orientationDensity_measurable.comp measurable_fst.snd).mul (measurable_snd.pow_const 44))
  change Measure.map (radiusScale (perimeter ∘ Prod.snd) ∘ reorder) rawMeasure = _
  rw [← Measure.map_map (PhysicalPolygonRadialJacobian.radiusScale_measurable
      (perimeter_measurable.comp measurable_snd)) reorder_preserving.measurable]
  have hm := map_weight reorder_preserving hW
  change Measure.map reorder rawMeasure = _ at hm
  rw [hm]
  simpa only [unsignedMeasure, baseMeasure, Measure.restrict_univ, unsignedDensity,
    Function.comp_apply] using
    (PhysicalPolygonRadialJacobian.map_product_radius_to_scale
      (frameMeasure.prod (volume : Measure Shape41)) (perimeter_measurable.comp measurable_snd)
      (fun p => PhysicalPolygonGauge.perimeter_pos p.2)
      (orientationDensity_measurable.comp measurable_snd))

private theorem branchLegs_rescale (b : Bool) (a : RawInput) :
    branchLegs b (rescale a) = signedRawLegs b a := by
  funext j
  rcases a with ⟨g, t, z⟩
  have he := rawLegs_normalized g t z j
  cases b
  · simpa only [branchLegs, rescale, radiusScale, reorder, signedRawLegs, signCorrect,
      PhysicalPolygonFrame.centered, Bool.false_eq_true, ite_false, mul_comm (perimeter z) t] using he.symm
  · simp only [branchLegs, rescale, radiusScale, reorder, signedRawLegs, signCorrect,
      PhysicalPolygonFrame.centered, ite_true, Pi.neg_apply, rotate_eq, map_neg, smul_neg,
      mul_comm (perimeter z) t] at *
    rw [he]

private theorem raw_frame (g : VacancySO3) : spinFrame g.val :=
  let h := Matrix.mem_specialOrthogonalGroup_iff.mp g.property
  ⟨(Matrix.mem_orthogonalGroup_iff' Axis ℝ).mp h.1, h.2⟩

private theorem proper_frame {g : Mat3} (h : spinFrame g) :
    g ∈ Matrix.specialOrthogonalGroup Axis ℝ :=
  Matrix.mem_specialOrthogonalGroup_iff.mpr
    ⟨(Matrix.mem_orthogonalGroup_iff' Axis ℝ).mpr h.1, h.2⟩

private def readTuple (p : FreeLegs) : Mat3 × Bool × ℝ × Shape41 :=
  PhysicalPolygonFrame.read (close p)

private theorem readTuple_measurable : Measurable readTuple :=
  PhysicalPolygonFrame.read_measurable.comp close_measurable

private theorem readTuple_branchLegs {a : Input} (hg : spinFrame a.1.1) (hρ : 0 < a.2)
    (b : Bool) (hz : a.1.2 ∈ PhysicalPolygonGauge.patch) :
    readTuple (branchLegs b a) = (a.1.1, b, a.2, a.1.2) := by
  unfold readTuple branchLegs
  rw [complete (centered_closed _ _ ?_)]
  · exact PhysicalPolygonFrame.read_shape hg hρ b hz
  · cases b <;> simp [signCorrect, PhysicalPolygonGauge.normalize_closed, Finset.sum_neg_distrib]

private theorem axes_head (z : Shape41) (hz : 0 < z 1) :
    vacancyAxes (head z 0) (head z 1) = axis := by
  let y : Order := Function.update (PhysicalPolygonGauge.raw z) 2 (vec 0 0 1)
  have h0 : y 0 = head z 0 := by
    simp [y, PhysicalPolygonGauge.raw_zero, head]
  have h1 : y 1 = head z 1 := by
    simp [y, PhysicalPolygonGauge.raw_one, head]
  have hg : bodyGauge false y := by
    change y 0 1 = 0 ∧ y 0 2 = 0 ∧ 0 < y 0 0 ∧
      y 1 2 = 0 ∧ 0 < y 1 1 ∧ 0 < y 2 2
    rw [h0, h1]
    simpa [y, head, vec_coord] using hz
  rw [← h0, ← h1, axes_body hg]

private theorem columns_raw (g : VacancySO3) {t : ℝ} (ht : 0 < t)
    {z : Shape41} (hz : 0 < z 1) :
    PhysicalPolygonFrame.columns (vacancyAxes (rawLegs (g, t, z) 0) (rawLegs (g, t, z) 1)) =
      g.val := by
  simp only [rawLegs]
  rw [axes_smul ht, ← asRotation_apply _ (raw_frame g), ← asRotation_apply _ (raw_frame g),
    axes_rotate, axes_head z hz]
  funext i j
  exact rotate_axis g.val j i

private theorem raw_injOn : InjOn rawLegs {a : RawInput | 0 < a.2.1 ∧ 0 < a.2.2 1} := by
  rintro ⟨g, t, z⟩ ⟨ht, hz⟩ ⟨g', t', z'⟩ ⟨ht', hz'⟩ hp
  have hg : g = g' := Subtype.ext (by
    rw [← columns_raw g ht hz, ← columns_raw g' ht' hz', hp])
  subst g'
  have hn (s : ℝ) (hs : 0 < s) (u : Shape41) : ‖rawLegs (g, s, u) 0‖ = s := by
    have h : ‖head u 0‖ = 1 := by
      change ‖vec 1 0 0‖ = 1
      have he : vec 1 0 0 = axis 0 := by
        ext i
        fin_cases i <;> norm_num [vec_coord, axis, EuclideanSpace.single, PiLp.single_apply]
      rw [he]
      simp [axis]
    simp only [rawLegs, norm_smul, Real.norm_of_nonneg hs.le, ← asRotation_apply _ (raw_frame g),
      LinearIsometryEquiv.norm_map, h, mul_one]
  have he : t = t' := by rw [← hn t ht z, ← hn t' ht' z', hp]
  subst t'
  have hh : head z = head z' := by
    funext j
    have hj := congrFun hp j
    simp only [rawLegs, ← asRotation_apply _ (raw_frame g)] at hj
    exact (asRotation g.val (raw_frame g)).val.injective
      ((smul_right_injective Space3 ht.ne') hj)
  have h : z = z' := by
    rw [← PhysicalPolygonGauge.readRaw_raw z, ← PhysicalPolygonGauge.readRaw_raw z',
      PhysicalPolygonGauge.raw, PhysicalPolygonGauge.raw, hh]
  subst z'
  rfl

private theorem signedRaw_injOn (b : Bool) :
    InjOn (signedRawLegs b) {a : RawInput | 0 < a.2.1 ∧ 0 < a.2.2 1} := by
  intro a ha a' ha' h
  apply raw_injOn ha ha'
  cases b
  · exact h
  · exact neg_injective h

private theorem raw_ae :
    ∀ᵐ a ∂rawMeasure, 0 < a.2.1 ∧ 0 < a.2.2 1 := by
  let r := volume.restrict (Ioi (0 : ℝ))
  let M := vacancySO3Haar.prod (r.prod (volume : Measure Shape41))
  have ht : ∀ᵐ a ∂M, 0 < a.2.1 := by
    have h : ∀ᵐ p ∂r.prod (volume : Measure Shape41), 0 < p.1 :=
      (Measure.quasiMeasurePreserving_fst (μ := r)).ae
        (ae_restrict_mem (μ := volume) measurableSet_Ioi)
    exact (Measure.quasiMeasurePreserving_snd (μ := vacancySO3Haar)).ae h
  have hw : Measurable (fun a : RawInput => ENNReal.ofReal (orientationDensity a.2.2 * a.2.1 ^ 44)) :=
    ENNReal.measurable_ofReal.comp
      ((orientationDensity_measurable.comp measurable_snd.snd).mul (measurable_snd.fst.pow_const 44))
  rw [rawMeasure, ae_withDensity_iff hw]
  filter_upwards [ht] with a ha hne
  refine ⟨ha, ?_⟩
  by_contra! h
  apply hne
  refine ENNReal.ofReal_eq_zero.mpr (mul_nonpos_of_nonpos_of_nonneg ?_ (pow_nonneg ha.le _))
  unfold orientationDensity
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) h

/-- Allowed input coordinates with the literal proper-frame and positive scale conditions. -/
def domain (U : Set Shape41) : Set Input :=
  {a | spinFrame a.1.1 ∧ a.1.2 ∈ pairedPatch U ∧ 0 < a.2}

private def branchDomain (U : Set Shape41) : Set Input :=
  {a | spinFrame a.1.1 ∧ a.1.2 ∈ U ∧ 0 < a.2}

private theorem spinFrame_measurable : MeasurableSet {g : Mat3 | spinFrame g} := by
  have hmul : Continuous (fun g : Mat3 => g.transpose * g) := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    change Continuous (fun g : Mat3 => ∑ k, g k i * g k j)
    fun_prop
  exact ((isClosed_eq hmul continuous_const).inter
    (isClosed_eq continuous_id.matrix_det continuous_const)).measurableSet

private theorem branchDomain_measurable {U : Set Shape41} (hU : MeasurableSet U) :
    MeasurableSet (branchDomain U) :=
  (measurable_fst.fst spinFrame_measurable).inter
    ((measurable_fst.snd hU).inter (measurable_snd measurableSet_Ioi))

theorem domain_measurable {U : Set Shape41} (hU : IsOpen U) : MeasurableSet (domain U) :=
  branchDomain_measurable (PhysicalPolygonMirror.pairedPatch_open hU).measurableSet

/-- Physical closed-polygon read, retaining both signs in the shape coordinate. -/
def read (p : FreeLegs) : Input :=
  let h := readTuple p
  ((h.1, signed h.2.1 h.2.2.2), h.2.2.1)

theorem read_measurable : Measurable read := by
  have hb : Measurable (fun p : FreeLegs => (readTuple p).2.1) :=
    measurable_snd.fst.comp readTuple_measurable
  have hz : Measurable (fun p : FreeLegs => (readTuple p).2.2.2) :=
    measurable_snd.snd.snd.comp readTuple_measurable
  have hsign : Measurable (fun p : FreeLegs =>
      signed (readTuple p).2.1 (readTuple p).2.2.2) :=
    Measurable.ite (hb (measurableSet_singleton true))
      (PhysicalPolygonMirror.mirror_measurable.comp hz) hz
  exact ((measurable_fst.comp readTuple_measurable).prodMk hsign).prodMk
    (measurable_snd.snd.fst.comp readTuple_measurable)

private def enter (b : Bool) (a : Input) : Input :=
  ((a.1.1, signed b a.1.2), a.2)

private theorem enter_measurable (b : Bool) : Measurable (enter b) := by
  cases b
  · exact measurable_id
  · exact (measurable_fst.fst.prodMk
      (PhysicalPolygonMirror.mirror_measurable.comp measurable_fst.snd)).prodMk measurable_snd

private theorem shape_unsigned_eq (y : Shape41) :
    shape y = signCorrect (isMirror y) (normalize (unsigned y)) := rfl

theorem read_legs {U : Set Shape41} (hU : U ⊆ positivePatch) {a : Input}
    (ha : a ∈ domain U) : read (legs a) = a := by
  have hu := PhysicalPolygonMirror.unsigned_mem (fun z hz => (hU hz).2) ha.2.1
  let u : Input := ((a.1.1, unsigned a.1.2), a.2)
  have h : legs a = branchLegs (isMirror a.1.2) u := rfl
  rw [h, read, readTuple_branchLegs (a := u) ha.1 ha.2.2 _ (hU hu).1]
  change ((a.1.1, signed (isMirror a.1.2) (unsigned a.1.2)), a.2) = a
  rw [PhysicalPolygonMirror.signed_unsigned]

/-- Exact Borel description of the image using the closed-polygon read. -/
theorem image_eq_read {U : Set Shape41} (hU : U ⊆ positivePatch) :
    legs '' domain U = read ⁻¹' domain U ∩ {p | legs (read p) = p} := by
  ext p
  constructor
  · rintro ⟨a, ha, rfl⟩
    simpa only [mem_inter_iff, mem_preimage, mem_ofPred_eq, read_legs hU ha] using
      (show a ∈ domain U ∧ legs a = legs a from ⟨ha, rfl⟩)
  · rintro ⟨hp, he⟩
    exact ⟨read p, hp, he⟩

theorem image_measurable {U : Set Shape41} (hU : IsOpen U) (hp : U ⊆ positivePatch) :
    MeasurableSet (legs '' domain U) := by
  rw [image_eq_read hp]
  exact (read_measurable (domain_measurable hU)).inter
    (measurableSet_eq_fun (legs_measurable.comp read_measurable) measurable_id)

private def branchImage (b : Bool) (U : Set Shape41) : Set FreeLegs :=
  branchLegs b '' branchDomain U

private def readUnsigned (p : FreeLegs) : Input :=
  let h := readTuple p
  ((h.1, h.2.2.2), h.2.2.1)

private theorem readUnsigned_measurable : Measurable readUnsigned :=
  ((measurable_fst.prodMk measurable_snd.snd.snd).prodMk measurable_snd.snd.fst).comp
    readTuple_measurable

private theorem readUnsigned_branch {U : Set Shape41} (hU : U ⊆ positivePatch) (b : Bool)
    {a : Input} (ha : a ∈ branchDomain U) : readUnsigned (branchLegs b a) = a := by
  rw [readUnsigned, readTuple_branchLegs ha.1 ha.2.2 b (hU ha.2.1).1]

private theorem branchImage_measurable {U : Set Shape41} (hU : MeasurableSet U)
    (hp : U ⊆ positivePatch) (b : Bool) : MeasurableSet (branchImage b U) := by
  have h : branchImage b U = readUnsigned ⁻¹' branchDomain U ∩
      {p | branchLegs b (readUnsigned p) = p} := by
    ext p
    constructor
    · rintro ⟨a, ha, rfl⟩
      change readUnsigned (branchLegs b a) ∈ branchDomain U ∧
        branchLegs b (readUnsigned (branchLegs b a)) = branchLegs b a
      rw [readUnsigned_branch hp b ha]
      exact ⟨ha, rfl⟩
    · rintro ⟨ha, he⟩
      exact ⟨readUnsigned p, ha, he⟩
  rw [h]
  exact (readUnsigned_measurable (branchDomain_measurable hU)).inter
    (measurableSet_eq_fun ((branchLegs_measurable b).comp readUnsigned_measurable) measurable_id)

private theorem branches_disjoint {U : Set Shape41} (hU : U ⊆ positivePatch) :
    Disjoint (branchImage false U) (branchImage true U) := by
  rw [Set.disjoint_left]
  rintro p ⟨a, ha, hpa⟩ ⟨a', ha', hpa'⟩
  have he := congrArg (fun p => (readTuple p).2.1) (hpa.trans hpa'.symm)
  rw [readTuple_branchLegs ha.1 ha.2.2 false (hU ha.2.1).1,
    readTuple_branchLegs ha'.1 ha'.2.2 true (hU ha'.2.1).1] at he
  exact Bool.false_ne_true he

private def shapeSelect (U : Set Shape41) : Set Input := {a | a.1.2 ∈ U}

private theorem unsignedMeasure_restrict {U : Set Shape41} (hU : MeasurableSet U) :
    (unsignedMeasure univ).restrict (shapeSelect U) = unsignedMeasure U := by
  have hs : shapeSelect U = (univ ×ˢ U) ×ˢ univ := by
    ext a
    simp [shapeSelect]
  unfold unsignedMeasure baseMeasure
  have hsel : MeasurableSet (shapeSelect U) := measurable_fst.snd hU
  rw [restrict_withDensity hsel, hs,
    ← Measure.prod_restrict, ← Measure.prod_restrict, Measure.restrict_univ,
    Measure.restrict_univ, Measure.restrict_univ]

private theorem rescale_mem (b : Bool) {U : Set Shape41} (hU : U ⊆ positivePatch)
    {a : RawInput} (ha : 0 < a.2.1 ∧ 0 < a.2.2 1) :
    signedRawLegs b a ∈ branchImage b U ↔ rescale a ∈ shapeSelect U := by
  constructor
  · rintro ⟨x, hx, he⟩
    let w : RawInput := (⟨x.1.1, proper_frame hx.1⟩, x.2 / perimeter x.1.2, x.1.2)
    have hw : 0 < w.2.1 ∧ 0 < w.2.2 1 :=
      ⟨div_pos hx.2.2 (PhysicalPolygonGauge.perimeter_pos _),
        perpendicular_pos (hU hx.2.1).1⟩
    have hwr : rescale w = x := by
      change ((x.1.1, x.1.2), perimeter x.1.2 * (x.2 / perimeter x.1.2)) = x
      rw [mul_div_cancel₀ _ (PhysicalPolygonGauge.perimeter_pos _).ne']
    have hwleg : signedRawLegs b w = signedRawLegs b a := by
      rw [← branchLegs_rescale, hwr, he]
    have hwa := signedRaw_injOn b hw ha hwleg
    rw [← hwa, hwr]
    exact hx.2.1
  · intro hz
    exact ⟨rescale a, ⟨raw_frame a.1, hz,
      mul_pos (PhysicalPolygonGauge.perimeter_pos _) ha.1⟩, branchLegs_rescale b a⟩

private theorem map_branch {U : Set Shape41} (hU : MeasurableSet U)
    (hp : U ⊆ positivePatch) (b : Bool) :
    Measure.map (branchLegs b) (unsignedMeasure U) = volume.restrict (branchImage b U) := by
  have hr : signedRawLegs b ⁻¹' branchImage b U =ᵐ[rawMeasure] rescale ⁻¹' shapeSelect U := by
    filter_upwards [raw_ae] with a ha
    exact propext (rescale_mem b hp ha)
  have hf : branchLegs b ∘ rescale = signedRawLegs b := funext (branchLegs_rescale b)
  have hsel : MeasurableSet (shapeSelect U) := measurable_fst.snd hU
  rw [← unsignedMeasure_restrict hU, ← rescale_map,
    Measure.restrict_map rescale_measurable hsel,
    Measure.map_map (branchLegs_measurable b) rescale_measurable, hf,
    ← Measure.restrict_congr_set hr]
  exact signedRawMeasure_map_restrict b (branchImage_measurable hU hp b)

private theorem base_ae {U : Set Shape41} (hU : MeasurableSet U) :
    ∀ᵐ a ∂baseMeasure U, a.1.2 ∈ U := by
  have h : ∀ᵐ a ∂frameMeasure.prod ((volume : Measure Shape41).restrict U), a.2 ∈ U :=
    (Measure.quasiMeasurePreserving_snd (μ := frameMeasure)).ae (ae_restrict_mem hU)
  exact (Measure.quasiMeasurePreserving_fst
    (ν := volume.restrict (Ioi (0 : ℝ)))).ae h

private theorem unsigned_ae {U : Set Shape41} (hU : MeasurableSet U) :
    ∀ᵐ a ∂unsignedMeasure U, a.1.2 ∈ U :=
  (withDensity_absolutelyContinuous _ _).ae_le (base_ae hU)

private theorem enter_unsigned {U : Set Shape41} (hU : U ⊆ positivePatch) {z : Shape41}
    (hz : z ∈ U) (b : Bool) :
    unsigned (signed b z) = z ∧ isMirror (signed b z) = b := by
  have hp := (hU hz).2
  have hu := PhysicalPolygonMirror.unsigned_pos hp
  have hm := PhysicalPolygonMirror.isMirror_pos hp
  cases b
  · exact ⟨hu, hm⟩
  · exact ⟨(PhysicalPolygonMirror.unsigned_mirror z).trans hu,
      by simp [signed, PhysicalPolygonMirror.isMirror_mirror, hm]⟩

private theorem legs_enter {U : Set Shape41} (hU : U ⊆ positivePatch) {a : Input}
    (ha : a.1.2 ∈ U) (b : Bool) :
    legs (enter b a) = branchLegs b a := by
  have h := enter_unsigned hU ha b
  change (fun j : Fin 15 => centered a.1.1 a.2 (shape (signed b a.1.2)) j.castSucc) =
    (fun j : Fin 15 => centered a.1.1 a.2 (signCorrect b (normalize a.1.2)) j.castSucc)
  rw [shape_unsigned_eq, h.1, h.2]

private theorem image_branches {U : Set Shape41} (hU : U ⊆ positivePatch) :
    legs '' domain U = branchImage false U ∪ branchImage true U := by
  ext p
  constructor
  · rintro ⟨a, ha, rfl⟩
    let u : Input := ((a.1.1, unsigned a.1.2), a.2)
    let b := isMirror a.1.2
    have hu : u ∈ branchDomain U :=
      ⟨ha.1, PhysicalPolygonMirror.unsigned_mem (fun z hz => (hU hz).2) ha.2.1, ha.2.2⟩
    have he : branchLegs b u = legs a := rfl
    have h : legs a ∈ branchImage b U := ⟨u, hu, he⟩
    cases hb : b
    · exact Or.inl (hb ▸ h)
    · exact Or.inr (hb ▸ h)
  · intro h
    have admit_branch (b : Bool) : branchImage b U ⊆ legs '' domain U := by
      rintro _ ⟨a, ha, rfl⟩
      have he : enter b a ∈ domain U :=
        ⟨ha.1, PhysicalPolygonMirror.signed_mem_paired (fun z hz => (hU hz).2) ha.2.1 b, ha.2.2⟩
      exact ⟨enter b a, he, legs_enter hU ha.2.1 b⟩
    exact h.elim (fun ha => admit_branch false ha) (fun ha => admit_branch true ha)

private def signedSide (b : Bool) (U : Set Shape41) : Set Shape41 :=
  if b then Neg.neg ⁻¹' U else U

private def signedWeight (a : Input) : ℝ≥0∞ :=
  ENNReal.ofReal (density a.1.2 * a.2 ^ 44)

private theorem signedWeight_measurable : Measurable signedWeight :=
  ENNReal.measurable_ofReal.comp
    ((density_measurable.comp measurable_fst.snd).mul (measurable_snd.pow_const 44))

private theorem enter_preserving {U : Set Shape41} (hU : MeasurableSet U)
    (hp : U ⊆ positivePatch) (b : Bool) :
    MeasurePreserving (enter b) (baseMeasure U) (baseMeasure (signedSide b U)) := by
  cases b
  · exact MeasurePreserving.id _
  · let f : Input → Input := fun a => ((a.1.1, -a.1.2), a.2)
    have hn := (Measure.measurePreserving_neg (volume : Measure Shape41)).restrict_preimage
      (measurable_neg hU)
    have hpre : (Neg.neg : Shape41 → Shape41) ⁻¹' (Neg.neg ⁻¹' U) = U := by
      ext z
      simp
    rw [hpre] at hn
    have hf : MeasurePreserving f (baseMeasure U) (baseMeasure (signedSide true U)) :=
      ((MeasurePreserving.id frameMeasure).prod hn).prod (MeasurePreserving.id _)
    refine ⟨enter_measurable true, ?_⟩
    rw [Measure.map_congr (show enter true =ᵐ[baseMeasure U] f from ?_), hf.map_eq]
    filter_upwards [base_ae hU] with a ha
    change ((a.1.1, PhysicalPolygonMirror.mirror a.1.2), a.2) = ((a.1.1, -a.1.2), a.2)
    rw [PhysicalPolygonMirror.mirror_eq_neg (hp ha).2.ne']

private theorem map_enter {U : Set Shape41} (hU : MeasurableSet U)
    (hp : U ⊆ positivePatch) (b : Bool) :
    Measure.map (enter b) (unsignedMeasure U) =
      (baseMeasure (signedSide b U)).withDensity signedWeight := by
  rw [unsignedMeasure, withDensity_congr_ae (show _ =ᵐ[baseMeasure U] signedWeight ∘ enter b from ?_)]
  · exact map_weight (enter_preserving hU hp b) signedWeight_measurable
  · filter_upwards [base_ae hU] with a ha
    change _ = ENNReal.ofReal (unsignedDensity (unsigned (signed b a.1.2)) * a.2 ^ 44)
    rw [(enter_unsigned hp ha b).1]

private theorem chartMeasure_split {U : Set Shape41} (hU : MeasurableSet U) (hp : U ⊆ positivePatch) :
    chartMeasure U = Measure.map (enter false) (unsignedMeasure U) +
      Measure.map (enter true) (unsignedMeasure U) := by
  have hd : Disjoint U (Neg.neg ⁻¹' U) := by
    rw [Set.disjoint_left]
    intro z hz hz'
    have h : 0 < z 0 := (hp hz).2
    have h' : 0 < -z 0 := (hp hz').2
    linarith
  rw [map_enter hU hp false, map_enter hU hp true]
  unfold chartMeasure baseMeasure
  rw [PhysicalPolygonMirror.pairedPatch, Measure.restrict_union hd (measurable_neg hU),
    Measure.prod_add, Measure.add_prod, withDensity_add_measure]
  rfl

/-- Exact Cartesian push-forward on the physical signed patch, with
probability Haar on proper frames and the perimeter-normalized density. -/
theorem chartMeasure_map {U : Set Shape41} (hU : IsOpen U) (hp : U ⊆ positivePatch) :
    Measure.map legs (chartMeasure U) = (volume : Measure FreeLegs).restrict (legs '' domain U) := by
  have h (b : Bool) : Measure.map (legs ∘ enter b) (unsignedMeasure U) =
      volume.restrict (branchImage b U) := by
    rw [Measure.map_congr (show legs ∘ enter b =ᵐ[unsignedMeasure U] branchLegs b from ?_),
      map_branch hU.measurableSet hp b]
    filter_upwards [unsigned_ae hU.measurableSet] with a ha
    exact legs_enter hp ha b
  rw [chartMeasure_split hU.measurableSet hp, Measure.map_add _ _ legs_measurable,
    Measure.map_map legs_measurable (enter_measurable false), h false,
    Measure.map_map legs_measurable (enter_measurable true), h true,
    image_branches hp, Measure.restrict_union (branches_disjoint hp)
      (branchImage_measurable hU.measurableSet hp true)]

theorem frameMeasure_ae_proper : ∀ᵐ g ∂frameMeasure, spinFrame g := by
  rw [ae_iff]
  change frameMeasure {g : Mat3 | spinFrame g}ᶜ = 0
  rw [frameMeasure, Measure.map_apply measurable_subtype_coe spinFrame_measurable.compl]
  have he : (Subtype.val : VacancySO3 → Mat3) ⁻¹' {g : Mat3 | spinFrame g}ᶜ = ∅ := by
    ext g
    simp [raw_frame g]
  rw [he, measure_empty]

/-- Inserting the proper-frame condition into the restricted product
does not change the Haar measure. -/
theorem baseMeasure_restrict (U : Set Shape41) :
    baseMeasure (pairedPatch U) =
      ((frameMeasure.prod (volume : Measure Shape41)).prod volume).restrict (domain U) := by
  let P := (frameMeasure.prod (volume : Measure Shape41)).prod (volume : Measure ℝ)
  let S : Set Input := (univ ×ˢ pairedPatch U) ×ˢ Ioi 0
  have hframe : ∀ᵐ a ∂frameMeasure.prod (volume : Measure Shape41), spinFrame a.1 :=
    (Measure.quasiMeasurePreserving_fst (ν := (volume : Measure Shape41))).ae frameMeasure_ae_proper
  have h : ∀ᵐ a ∂P, spinFrame a.1.1 :=
    (Measure.quasiMeasurePreserving_fst (ν := (volume : Measure ℝ))).ae hframe
  have he : S =ᵐ[P] domain U := by
    filter_upwards [h] with a ha
    simp [S, domain, ha]
  have hm : baseMeasure (pairedPatch U) = P.restrict S := by
    unfold baseMeasure P S
    rw [← Measure.prod_restrict, ← Measure.prod_restrict, Measure.restrict_univ]
  exact hm.trans (Measure.restrict_congr_set he)

/-- Normalized forward law with the literal admissible domain and the
measurable physical image specified by the closed-polygon read. -/
theorem chartMeasure_map_restrict {U : Set Shape41} (hU : IsOpen U) (hp : U ⊆ positivePatch) :
    Measure.map legs
        ((((frameMeasure.prod (volume : Measure Shape41)).prod volume).restrict (domain U)).withDensity
          (fun a => ENNReal.ofReal (density a.1.2 * a.2 ^ 44))) =
      (volume : Measure FreeLegs).restrict (read ⁻¹' domain U ∩ {p | legs (read p) = p}) := by
  rw [← baseMeasure_restrict U, ← image_eq_read hp]
  exact chartMeasure_map hU hp

end QG.Scalar.Microscopic.PhysicalPolygonCentredMeasure
