import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingHardQuotient

/-! Signed affine volume separates the two antipodal halves of a hard band. -/

noncomputable section
open Set Filter MeasureTheory QG.ScalarModel QG.ScalarModel.BH QG.Canonical.BindingRanges
open scoped BigOperators Classical ENNReal Topology Matrix

namespace QG.Scalar.Binding.MovingHardHanded

open MovingHardQuotient
open private vacancyLengthSort vacancyLengthSort_unique vacancyFrameShape_isometry_perm
  from QG.Scalar.BlackHoles.Binding.Vacancies.VacancyRotationFrame
open private orientation_eq_det orientationMatrix from QG.Scalar.BlackHoles.Binding.Vacancies.VacancyOrbit
open private orientation_comp_continuous isOpen_forall_finite isOpen_imp
  from QG.Scalar.BlackHoles.Binding.Vacancies.VacancyShape

private def DistinctLengths {n : ℕ} (y : Shell n) : Prop :=
  Pairwise fun i j => ‖y i‖ ≠ ‖y j‖

private theorem distinct_open (n : ℕ) : IsOpen {y : Shell n | DistinctLengths y} := by
  apply isOpen_forall_finite
  intro i
  apply isOpen_forall_finite
  intro j
  apply isOpen_imp
  exact (isClosed_eq (continuous_apply i).norm (continuous_apply j).norm).isOpen_compl

private theorem distinct_order {n : ℕ} {y : Shell n} (hy : DistinctLengths y) :
    VacancyOrdered (y ∘ vacancyLengthSort y) := by
  refine (Tuple.monotone_sort fun i => ‖y i‖).strictMono_of_injective ?_
  intro i j h
  by_contra hne
  exact hy ((vacancyLengthSort y).injective.ne hne) h

private theorem order_eventually {n : ℕ} {y : Shell n} (hy : DistinctLengths y) :
    ∀ᶠ z in 𝓝 y, vacancyLengthSort z = vacancyLengthSort y := by
  let π := vacancyLengthSort y
  let U := ⋂ i : Fin n, ⋂ j : Fin n, ⋂ _ : i < j,
    {z : Shell n | ‖z (π i)‖ < ‖z (π j)‖}
  have ho : IsOpen U := isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    isOpen_iInter_of_finite fun _ => isOpen_lt (continuous_apply (π i)).norm
      (continuous_apply (π j)).norm
  have hU (z : Shell n) : z ∈ U ↔ VacancyOrdered (z ∘ π) := by
    simp [U, VacancyOrdered, StrictMono]
  filter_upwards [ho.mem_nhds ((hU y).mpr (distinct_order hy))] with z hz
  exact (vacancyLengthSort_unique ((hU z).mp hz)).symm

private theorem distinct_isometry_perm {n : ℕ} (y : Shell n)
    (g : Space3 ≃ₗᵢ[ℝ] Space3) (e : Equiv.Perm (Fin n)) :
    DistinctLengths (fun j => g (y (e j))) ↔ DistinctLengths y := by
  constructor
  · intro h i j hij
    simpa only [g.norm_map, Equiv.apply_symm_apply] using h (e.symm.injective.ne hij)
  · intro h i j hij
    simpa only [g.norm_map] using h (e.injective.ne hij)

private theorem order_isometry_perm {n : ℕ} {y : Shell n} (hy : DistinctLengths y)
    (g : Space3 ≃ₗᵢ[ℝ] Space3) (e : Equiv.Perm (Fin n)) :
    vacancyLengthSort (fun j => g (y (e j))) = (vacancyLengthSort y).trans e.symm := by
  symm
  apply vacancyLengthSort_unique
  intro i j hij
  change ‖g (y (e (e.symm (vacancyLengthSort y i))))‖ <
    ‖g (y (e (e.symm (vacancyLengthSort y j))))‖
  simpa only [g.norm_map, Equiv.apply_symm_apply, Function.comp_apply] using distinct_order hy hij

/-- The four longest legs in decreasing length order. -/
def longest {n : ℕ} (h4 : 4 ≤ n) (y : Shell n) : Fin 4 → Fin n :=
  fun j => vacancyLengthSort y (Fin.rev (Fin.castLE h4 j))

theorem longest_injective {n : ℕ} (h4 : 4 ≤ n) (y : Shell n) :
    Function.Injective (longest h4 y) :=
  (vacancyLengthSort y).injective.comp (Fin.rev_injective.comp (Fin.castLE_injective h4))

/-- Signed affine volume in length order, extended by zero at length ties. -/
def handedness {n : ℕ} (h4 : 4 ≤ n) (y : Shell n) : ℝ :=
  if DistinctLengths y then vacancyOrientation (y ∘ longest h4 y) else 0

private theorem handedness_continuousAt {n : ℕ} (h4 : 4 ≤ n)
    {y : Shell n} (hy : DistinctLengths y) : ContinuousAt (handedness h4) y := by
  apply (orientation_comp_continuous (longest h4 y)).continuousAt.congr_of_eventuallyEq
  filter_upwards [(distinct_open n).eventually_mem hy, order_eventually hy] with z hz he
  have hlong : longest h4 z = longest h4 y :=
    congrArg (fun π : Equiv.Perm (Fin n) => fun i : Fin 4 => π (Fin.castLE h4 i).rev) he
  simp only [handedness, ite_eq_left hz, hlong]

theorem handedness_measurable {n : ℕ} (h4 : 4 ≤ n) : Measurable (handedness h4) := by
  let S : Set (Shell n) := {y | DistinctLengths y}
  have hc : Continuous (fun y : S => handedness h4 y.val) := by
    rw [continuous_iff_continuousAt]
    exact fun y => (handedness_continuousAt h4 y.property).comp continuous_subtype_val.continuousAt
  have he : handedness h4 = fun y => if hy : y ∈ S then handedness h4 (⟨y, hy⟩ : S).val else 0 := by
    funext y
    by_cases hy : DistinctLengths y <;> simp [handedness, S, hy]
  rw [he]
  exact hc.measurable.dite measurable_const (distinct_open n).measurableSet

private theorem orientation_nonzero {p : Shell 4} (h : AffineIndependent ℝ p) :
    vacancyOrientation p ≠ 0 := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ p 0] at h
  have h' := (linearIndependent_equiv (finSuccAboveEquiv (0 : Fin 4))).mpr h
  have hm := h'.map' (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toLinearMap
    (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).ker
  have hcol : LinearIndependent ℝ (orientationMatrix p).col := by
    convert hm using 1
    funext i j
    simp [orientationMatrix, Matrix.col, Function.comp_def, finSuccAboveEquiv_apply]
  rw [orientation_eq_det]
  exact ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_cols_iff_isUnit.mp hcol)).ne_zero

theorem handedness_ne_zero {n : ℕ} (h4 : 4 ≤ n) {y : Shell n} (hy : y ∈ MovingHardGeometry.patch n) :
    handedness h4 y ≠ 0 := by
  have hd : DistinctLengths y := hy.2.2.1
  rw [handedness, ite_eq_left hd]
  exact orientation_nonzero (hy.2.2.2 _ (longest_injective h4 y))

theorem handedness_act {n : ℕ} (h4 : 4 ≤ n) (R : VacancyRotation)
    (e : Equiv.Perm (Fin n)) (y : Shell n) :
    handedness h4 (vacancyAct R e y) = handedness h4 y := by
  have hd := distinct_isometry_perm y R.val e
  unfold handedness
  change (if DistinctLengths (fun j => R.val (y (e j))) then _ else 0) = _
  rw [hd]
  split
  · rename_i hy
    have he : vacancyAct R e y ∘ longest h4 (vacancyAct R e y) =
        R.val ∘ (y ∘ longest h4 y) := by
      funext i
      have ho := order_isometry_perm hy R.val e
      change vacancyLengthSort (vacancyAct R e y) = _ at ho
      change R.val (y (e (vacancyLengthSort (vacancyAct R e y) _))) =
        R.val (y (vacancyLengthSort y _))
      rw [ho, Equiv.trans_apply, Equiv.apply_symm_apply]
    rw [he, vacancyOrientation_rotation]
  · rfl

open private rotationIdentity from QG.Scalar.BlackHoles.Binding.Vacancies.VacancyOrbit

theorem handedness_perm {n : ℕ} (h4 : 4 ≤ n) (e : Equiv.Perm (Fin n)) (y : Shell n) :
    handedness h4 (y ∘ e) = handedness h4 y :=
  handedness_act h4 rotationIdentity e y

theorem handedness_neg {n : ℕ} (h4 : 4 ≤ n) (y : Shell n) :
    handedness h4 (-y) = -handedness h4 y := by
  have ho : vacancyLengthSort (-y) = vacancyLengthSort y := by simp [vacancyLengthSort]
  have he : longest h4 (-y) = longest h4 y :=
    congrArg (fun π : Equiv.Perm (Fin n) => fun i : Fin 4 => π (Fin.castLE h4 i).rev) ho
  have hD : DistinctLengths (-y) ↔ DistinctLengths y := by
    simp only [DistinctLengths, Pi.neg_apply, norm_neg]
  rw [handedness, handedness, hD]
  split
  · rw [he]
    exact vacancyOrientation_neg _
  · simp

private theorem four_le {m : ℕ} (hn : m + 2 = 8 ∨ m + 2 = 9) : 4 ≤ m + 2 := by
  rcases hn with h | h <;> omega

private def orientationRegion {n : ℕ} (h4 : 4 ≤ n) (s : Bool) : Set (Shell n) :=
  if s then {y | 0 < handedness h4 y} else {y | handedness h4 y < 0}

private theorem region_open {n : ℕ} (h4 : 4 ≤ n) (s : Bool) :
    IsOpen (orientationRegion h4 s) := by
  apply isOpen_iff_mem_nhds.mpr
  intro y hy
  cases s
  · change handedness h4 y < 0 at hy
    have hd : DistinctLengths y := by
      by_contra hn
      simp [handedness, hn] at hy
    exact (handedness_continuousAt h4 hd) (isOpen_Iio.mem_nhds hy)
  · change 0 < handedness h4 y at hy
    have hd : DistinctLengths y := by
      by_contra hn
      simp [handedness, hn] at hy
    exact (handedness_continuousAt h4 hd) (isOpen_Ioi.mem_nhds hy)

private theorem region_act {n : ℕ} (h4 : 4 ≤ n) (s : Bool) (R : VacancyRotation)
    (e : Equiv.Perm (Fin n)) (y : Shell n) :
    vacancyAct R e y ∈ orientationRegion h4 s ↔ y ∈ orientationRegion h4 s := by
  cases s <;> simp [orientationRegion, handedness_act]

private theorem region_neg {n : ℕ} (h4 : 4 ≤ n) (s : Bool) (y : Shell n) :
    -y ∈ orientationRegion h4 s ↔ y ∈ orientationRegion h4 (!s) := by
  cases s <;> simp [orientationRegion, handedness_neg]

/-- The half-band with positive signed volume for true and negative volume for false. -/
def side {m : ℕ} (hn : m + 2 = 8 ∨ m + 2 = 9)
    (F : Bands (m + 2)) (j : ℕ) (s : Bool) : Set (Shell (m + 2)) :=
  F.sets j ∩ orientationRegion (four_le hn) s

theorem side_subset {m : ℕ} (hn : m + 2 = 8 ∨ m + 2 = 9)
    (F : Bands (m + 2)) (j : ℕ) (s : Bool) : side hn F j s ⊆ F.sets j :=
  inter_subset_left

theorem side_relative_open {m : ℕ} (hn : m + 2 = 8 ∨ m + 2 = 9)
    (F : Bands (m + 2)) (j : ℕ) (s : Bool) :
    ∃ U, IsOpen U ∧ side hn F j s = normalizedShapeSpace (m + 2) ∩ U := by
  obtain ⟨U, ho, hU⟩ := F.relativeOpen j
  refine ⟨U ∩ orientationRegion (four_le hn) s, ho.inter (region_open _ _), ?_⟩
  rw [side, hU, inter_assoc]

theorem side_measurable {m : ℕ} (hn : m + 2 = 8 ∨ m + 2 = 9)
    (F : Bands (m + 2)) (j : ℕ) (s : Bool) : MeasurableSet (side hn F j s) :=
  (F.measurable j).inter (region_open _ _).measurableSet

theorem side_act {m : ℕ} (hn : m + 2 = 8 ∨ m + 2 = 9)
    (F : Bands (m + 2)) (j : ℕ) (s : Bool) (R : VacancyRotation)
    (e : Equiv.Perm (Fin (m + 2))) (y : Shell (m + 2)) :
    vacancyAct R e y ∈ side hn F j s ↔ y ∈ side hn F j s := by
  have h : vacancyAct R e y ∈ F.sets j ↔ y ∈ F.sets j := F.invariant j R.val e y
  simp only [side, mem_inter_iff, h, region_act]

theorem side_perm {m : ℕ} (hn : m + 2 = 8 ∨ m + 2 = 9)
    (F : Bands (m + 2)) (j : ℕ) (s : Bool)
    (e : Equiv.Perm (Fin (m + 2))) (y : Shell (m + 2)) :
    y ∘ e ∈ side hn F j s ↔ y ∈ side hn F j s :=
  side_act hn F j s rotationIdentity e y

theorem side_neg {m : ℕ} (hn : m + 2 = 8 ∨ m + 2 = 9)
    (F : Bands (m + 2)) (j : ℕ) (s : Bool) (y : Shell (m + 2)) :
    -y ∈ side hn F j s ↔ y ∈ side hn F j (!s) := by
  have he : -y ∈ F.sets j ↔ y ∈ F.sets j :=
    F.invariant j (LinearIsometryEquiv.neg ℝ (E := Space3)) (Equiv.refl _) y
  simp only [side, mem_inter_iff, he, region_neg]

theorem sides_disjoint {m : ℕ} (hn : m + 2 = 8 ∨ m + 2 = 9)
    (F : Bands (m + 2)) (j : ℕ) (s : Bool) :
    Disjoint (side hn F j s) (side hn F j (!s)) := by
  apply Set.disjoint_left.mpr
  intro y h₁ h₂
  cases s
  · have hpos : 0 < handedness (four_le hn) y := h₂.2
    have hneg : handedness (four_le hn) y < 0 := h₁.2
    exact (hpos.trans hneg).false
  · have hpos : 0 < handedness (four_le hn) y := h₁.2
    have hneg : handedness (four_le hn) y < 0 := h₂.2
    exact (hpos.trans hneg).false

theorem sides_union {m : ℕ} (hn : m + 2 = 8 ∨ m + 2 = 9)
    (F : Bands (m + 2)) (j : ℕ) (s : Bool) :
    side hn F j s ∪ side hn F j (!s) = F.sets j := by
  refine subset_antisymm (union_subset (side_subset hn F j s) (side_subset hn F j (!s))) ?_
  intro y hy
  have h := handedness_ne_zero (four_le hn) (F.subset j hy)
  rcases lt_or_gt_of_ne h with hneg | hpos <;> cases s
  · exact Or.inl ⟨hy, hneg⟩
  · exact Or.inr ⟨hy, hneg⟩
  · exact Or.inr ⟨hy, hpos⟩
  · exact Or.inl ⟨hy, hpos⟩

open HardFibreDensity
open private Patch.restShape Patch.mass from QG.Scalar.BlackHoles.Binding.MovingFibres.HardFibreDensity

theorem reference_isometry (c : Constants) {m : ℕ} (hn : m + 2 = 8 ∨ m + 2 = 9)
    (g : Space3 ≃ₗᵢ[ℝ] Space3) :
    Measure.map (vacancyShellIsometry g (m + 2)) (reference c hn) = reference c hn := by
  let P := MovingHardGeometry.densityPatch c (n := m + 1) hn
  let J := vacancyShellIsometry g (m + 2)
  let E := J.toHomeomorph.toMeasurableEquiv
  let μ := vacancyRestFibre c (n := m + 1) 1
  let S := shape ⁻¹' P.shapes
  have hμ : Measure.map E μ = μ := vacancyRestFibre_frameIsometry c 1 g
  have hcomm : J ∘ shape = shape ∘ J := by
    funext k
    exact (vacancyFrameShape_isometry_perm g (Equiv.refl _) k).symm
  have hS : E ⁻¹' S = S := by
    ext k
    change shape (J k) ∈ P.shapes ↔ shape k ∈ P.shapes
    have hk : J (shape k) = shape (J k) := congrFun hcomm k
    rw [← hk]
    exact P.invariant g (Equiv.refl _) (shape k)
  have hrestrict : Measure.map J (μ.restrict S) = μ.restrict S := by
    change Measure.map E (μ.restrict S) = μ.restrict S
    rw [← hS, ← E.restrict_map, hμ, hS]
  have hJ := J.continuous.measurable
  have hs := vacancyShape_measurable (m + 2)
  change Measure.map J ((Patch.mass P)⁻¹ • Measure.map shape (μ.restrict S)) =
    (Patch.mass P)⁻¹ • Measure.map shape (μ.restrict S)
  rw [Measure.map_smul _ hJ.aemeasurable, Measure.map_map hJ hs, hcomm,
    ← Measure.map_map hs hJ, hrestrict]

theorem reference_neg (c : Constants) {m : ℕ} (hn : m + 2 = 8 ∨ m + 2 = 9) :
    Measure.map (fun y : Shell (m + 2) => -y) (reference c hn) = reference c hn :=
  reference_isometry c hn (LinearIsometryEquiv.neg ℝ (E := Space3))

theorem side_equal_mass (c : Constants) {m : ℕ} (hn : m + 2 = 8 ∨ m + 2 = 9)
    (F : Bands (m + 2)) (j : ℕ) (s : Bool) :
    reference c hn (side hn F j s) = reference c hn (side hn F j (!s)) := by
  have he : (fun y => -y) ⁻¹' side hn F j s = side hn F j (!s) :=
    Set.ext (side_neg hn F j s)
  rw [← he, ← Measure.map_apply measurable_neg (side_measurable hn F j s), reference_neg]

theorem side_half_mass (c : Constants) {m : ℕ} (hn : m + 2 = 8 ∨ m + 2 = 9)
    (F : Bands (m + 2)) (j : ℕ) (s : Bool) :
    reference c hn (side hn F j s) = reference c hn (F.sets j) / 2 := by
  let μ := reference c hn
  have ht : μ (F.sets j) = 2 * μ (side hn F j s) := by
    rw [← sides_union hn F j s, measure_union (sides_disjoint hn F j s) (side_measurable hn F j (!s)),
      ← side_equal_mass c hn F j s, two_mul]
  calc
    μ (side hn F j s) = μ (side hn F j s) * (2 * (2 : ℝ≥0∞)⁻¹) := by
      rw [ENNReal.mul_inv_cancel (by norm_num) (by norm_num), mul_one]
    _ = μ (F.sets j) / 2 := by rw [← mul_assoc, mul_comm (μ (side hn F j s)) 2, ← ht, div_eq_mul_inv]

theorem side_mass (c : Constants) {m : ℕ} (hn : m + 2 = 8 ∨ m + 2 = 9)
    (F : Bands (m + 2)) (j : ℕ) (s : Bool) :
    0 < reference c hn (side hn F j s) ∧ reference c hn (side hn F j s) < ⊤ := by
  refine ⟨?_, (measure_mono (side_subset hn F j s)).trans_lt (band_mass c hn F j).2⟩
  rw [side_half_mass]
  exact ENNReal.mul_pos (band_mass c hn F j).1.ne' (by norm_num)

/-- A signed half-band retains Haar frame measure, scaled by its mass. -/
theorem side_haar (c : Constants) {m : ℕ} (hn : m + 2 = 8 ∨ m + 2 = 9)
    (F : Bands (m + 2)) (j : ℕ) (s : Bool) :
    Measure.map MovingHardQuotient.frame ((reference c hn).restrict (side hn F j s)) =
      reference c hn (side hn F j s) • vacancySO3Haar := by
  let μ := reference c hn
  let T := orientationRegion (four_le hn) s
  let w : Shell (m + 2) → ℝ≥0∞ := T.indicator 1
  have hT : MeasurableSet T := (region_open _ _).measurableSet
  have hw : Measurable w := measurable_const.indicator hT
  have hb (y : Shell (m + 2)) : w y ≤ 1 := by
    by_cases hy : y ∈ T <;> simp [w, hy]
  have hrot (R : VacancyRotation) (y : Shell (m + 2)) :
      w (vacancyShellIsometry R.val (m + 2) y) = w y := by
    have he : vacancyShellIsometry R.val (m + 2) y ∈ T ↔ y ∈ T :=
      region_act _ _ R (Equiv.refl _) y
    simp only [w, indicator_apply, he, Pi.one_apply]
  have h := band_weighted_haar c hn F j hw ENNReal.one_lt_top hb hrot
  change Measure.map MovingHardQuotient.frame ((μ.withDensity w).restrict (F.sets j)) =
    (∫⁻ y in F.sets j, w y ∂μ) • vacancySO3Haar at h
  rw [← withDensity_apply _ (F.measurable j), show w = T.indicator 1 from rfl,
    withDensity_indicator_one hT, Measure.restrict_restrict (F.measurable j),
    Measure.restrict_apply (F.measurable j)] at h
  exact h

/-- The normalized conditional reference on one signed side. -/
def sideReference (c : Constants) {m : ℕ} (hn : m + 2 = 8 ∨ m + 2 = 9)
    (F : Bands (m + 2)) (j : ℕ) (s : Bool) : Measure (Shell (m + 2)) :=
  (reference c hn (side hn F j s))⁻¹ • (reference c hn).restrict (side hn F j s)

theorem sideReference_probability (c : Constants) {m : ℕ} (hn : m + 2 = 8 ∨ m + 2 = 9)
    (F : Bands (m + 2)) (j : ℕ) (s : Bool) :
    IsProbabilityMeasure (sideReference c hn F j s) := by
  have hm := side_mass c hn F j s
  refine ⟨?_⟩
  rw [sideReference, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
    ENNReal.inv_mul_cancel hm.1.ne' hm.2.ne]

theorem sideReference_support (c : Constants) {m : ℕ} (hn : m + 2 = 8 ∨ m + 2 = 9)
    (F : Bands (m + 2)) (j : ℕ) (s : Bool) :
    ∀ᵐ y ∂sideReference c hn F j s, y ∈ side hn F j s := by
  rw [sideReference, Measure.ae_ennreal_smul_measure_iff
    (ENNReal.inv_ne_zero.mpr (side_mass c hn F j s).2.ne)]
  exact ae_restrict_mem (side_measurable hn F j s)

theorem sideReference_neg (c : Constants) {m : ℕ} (hn : m + 2 = 8 ∨ m + 2 = 9)
    (F : Bands (m + 2)) (j : ℕ) (s : Bool) :
    Measure.map (fun y : Shell (m + 2) => -y) (sideReference c hn F j s) =
      sideReference c hn F j (!s) := by
  let J := (LinearIsometryEquiv.neg ℝ (E := Shell (m + 2))).toHomeomorph.toMeasurableEquiv
  let μ := reference c hn
  have hJ : Measure.map J μ = μ := reference_neg c hn
  have hpre : J ⁻¹' side hn F j (!s) = side hn F j s := by
    ext y
    change -y ∈ side hn F j (!s) ↔ y ∈ side hn F j s
    rw [side_neg, Bool.not_not]
  have hrest : Measure.map J (μ.restrict (side hn F j s)) = μ.restrict (side hn F j (!s)) := by
    rw [← hpre, ← J.restrict_map, hJ]
  change Measure.map J ((μ (side hn F j s))⁻¹ • μ.restrict (side hn F j s)) =
    (μ (side hn F j (!s)))⁻¹ • μ.restrict (side hn F j (!s))
  rw [Measure.map_smul _ J.measurable.aemeasurable, hrest, side_equal_mass c hn F j s]

theorem sideReference_haar (c : Constants) {m : ℕ} (hn : m + 2 = 8 ∨ m + 2 = 9)
    (F : Bands (m + 2)) (j : ℕ) (s : Bool) :
    Measure.map MovingHardQuotient.frame (sideReference c hn F j s) = vacancySO3Haar := by
  have hm := side_mass c hn F j s
  rw [sideReference, Measure.map_smul _ (frame_measurable m).aemeasurable,
    side_haar c hn F j s, smul_smul, ENNReal.inv_mul_cancel hm.1.ne' hm.2.ne, one_smul]

/-- The existing physical half-density gives the same signed conditional reference on each recoil fibre. -/
theorem fixedShape_sideReference (c : Constants) {m : ℕ} (hn : m + 2 = 8 ∨ m + 2 = 9)
    (F : Bands (m + 2)) (j : ℕ) (s : Bool) (d : ℝ) (p : Space3) (hz : ‖p‖ < d / 100) :
    let P := MovingHardGeometry.densityPatch c (n := m + 1) hn
    let μ := (vacancyMovingFibre c (d, p)).withDensity
      (fun k => ENNReal.ofReal (P.halfDensity k ^ 2))
    Measure.map shape
      ((reference c hn (side hn F j s))⁻¹ • (μ.restrict (shape ⁻¹' side hn F j s))) =
      sideReference c hn F j s := by
  dsimp only
  rw [Measure.map_smul _ (vacancyShape_measurable _).aemeasurable,
    ← Measure.restrict_map (vacancyShape_measurable _) (side_measurable hn F j s),
    (MovingHardGeometry.densityPatch c (n := m + 1) hn).fixedShape d p hz]
  rfl

theorem physical_side_haar (c : Constants) {m : ℕ} (hn : m + 2 = 8 ∨ m + 2 = 9)
    (F : Bands (m + 2)) (j : ℕ) (s : Bool) (d : ℝ) (p : Space3) (hz : ‖p‖ < d / 100) :
    let P := MovingHardGeometry.densityPatch c (n := m + 1) hn
    let μ := (vacancyMovingFibre c (d, p)).withDensity
      (fun k => ENNReal.ofReal (P.halfDensity k ^ 2))
    Measure.map (MovingHardQuotient.frame ∘ shape)
      ((reference c hn (side hn F j s))⁻¹ • (μ.restrict (shape ⁻¹' side hn F j s))) =
      vacancySO3Haar := by
  dsimp only
  rw [← Measure.map_map (frame_measurable m) (vacancyShape_measurable _),
    fixedShape_sideReference c hn F j s d p hz, sideReference_haar]

end QG.Scalar.Binding.MovingHardHanded
