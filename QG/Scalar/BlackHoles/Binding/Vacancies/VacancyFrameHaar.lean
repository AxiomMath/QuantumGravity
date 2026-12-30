import QG.Scalar.BlackHoles.Binding.Vacancies.VacancyFramePatches
import QG.Scalar.BlackHoles.Binding.Vacancies.VacancyFibreCovariance
import Mathlib.MeasureTheory.Measure.Haar.Basic

/-! Haar marginals of the proper rotation coordinate on the physical rest fibres. -/

noncomputable section

open Set Filter TopologicalSpace MeasureTheory QG.ScalarModel QG.Canonical.BindingRanges
open scoped ENNReal BigOperators InnerProductSpace Matrix Topology Classical

namespace QG.Scalar.Binding

abbrev VacancySO3 := Matrix.specialOrthogonalGroup (Fin 3) ℝ

instance vacancySO3_topologicalGroup : IsTopologicalGroup VacancySO3 where
  continuous_mul := by
    apply Continuous.subtype_mk
    exact (continuous_subtype_val.comp continuous_fst).mul
      (continuous_subtype_val.comp continuous_snd)
  continuous_inv := by
    apply Continuous.subtype_mk
    change Continuous (fun g : VacancySO3 => g.valᴴ)
    exact continuous_subtype_val.matrix_conjTranspose

private theorem vacancySO3_transpose_mul (g : VacancySO3) : g.valᵀ * g.val = 1 :=
  (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp
    (Matrix.mem_specialOrthogonalGroup_iff.mp g.property).1

instance vacancySO3_compactSpace : CompactSpace VacancySO3 := by
  apply isCompact_iff_compactSpace.mp
  have hcompact : IsCompact ((Icc (-1) 1 : Set ℝ).matrix : Set (Matrix (Fin 3) (Fin 3) ℝ)) :=
    isCompact_Icc.matrix
  refine hcompact.of_isClosed_subset ?_ ?_
  · have hclosed : IsClosed {A : Matrix (Fin 3) (Fin 3) ℝ | Aᵀ * A = 1 ∧ A.det = 1} :=
      (isClosed_eq (continuous_id.matrix_transpose.mul continuous_id) continuous_const).inter
        (isClosed_eq continuous_id.matrix_det continuous_const)
    have he : (VacancySO3 : Set (Matrix (Fin 3) (Fin 3) ℝ)) =
        {A | Aᵀ * A = 1 ∧ A.det = 1} := by
      ext A
      change A ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ ↔ _
      rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ]
      rfl
    exact he ▸ hclosed
  · intro A hA i j
    let g : VacancySO3 := ⟨A, hA⟩
    have hcol : ∑ k, (A k j) ^ 2 = 1 := by
      have h := congrFun (congrFun (vacancySO3_transpose_mul g) j) j
      simpa [Matrix.mul_apply, Matrix.transpose_apply, pow_two, g] using h
    have hle : (A i j) ^ 2 ≤ 1 := hcol ▸
      Finset.single_le_sum (f := fun k => (A k j) ^ 2) (fun k _ => sq_nonneg _) (Finset.mem_univ i)
    exact abs_le.mp ((sq_le_one_iff_abs_le_one _).mp hle)

instance vacancySO3_secondCountableTopology : SecondCountableTopology VacancySO3 :=
  @secondCountableTopology_induced VacancySO3 (Matrix (Fin 3) (Fin 3) ℝ) inferInstance
    (inferInstanceAs (SecondCountableTopology (Fin 3 → Fin 3 → ℝ))) Subtype.val

private def vacancySO3_univ : PositiveCompacts VacancySO3 :=
  ⟨⟨univ, isCompact_univ⟩, by simp⟩

/-- Haar probability measure on the group of proper spatial rotation matrices. -/
def vacancySO3Haar : Measure VacancySO3 :=
  Measure.haarMeasure vacancySO3_univ

@[simp] theorem vacancySO3Haar_univ : vacancySO3Haar univ = 1 :=
  Measure.haarMeasure_self (K₀ := vacancySO3_univ)

instance vacancySO3Haar_isProbability : IsProbabilityMeasure vacancySO3Haar :=
  ⟨vacancySO3Haar_univ⟩

instance vacancySO3Haar_isHaarMeasure : Measure.IsHaarMeasure vacancySO3Haar :=
  Measure.isHaarMeasure_haarMeasure vacancySO3_univ

private def vacancySO3Basis : OrthonormalBasis (Fin 3) ℝ Space3 :=
  EuclideanSpace.basisFun (Fin 3) ℝ

private def vacancySO3Frame (g : VacancySO3) : VacancyProperFrame := by
  let a (j : Fin 3) : Space3 := WithLp.toLp 2 (fun i => g.val i j)
  refine ⟨a, ?_, ?_⟩
  · rw [orthonormal_iff_ite]
    intro i j
    have h := congrFun (congrFun (vacancySO3_transpose_mul g) i) j
    change ⟪a i, a j⟫_ℝ = _
    unfold a
    rw [EuclideanSpace.inner_toLp_toLp, star_trivial, dotProduct_comm]
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, dotProduct] using h
  · change vacancySO3Basis.toBasis.det a = 1
    have hd := (Matrix.mem_specialOrthogonalGroup_iff.mp g.property).2
    rw [Module.Basis.det_apply]
    exact hd

theorem vacancySpatialRotationMatrix_surjective :
    Function.Surjective vacancySpatialRotationMatrix := by
  intro g
  let a := vacancySO3Frame g
  refine ⟨a.rotation, Subtype.ext ?_⟩
  change vacancySO3Basis.toBasis.toMatrix (a.rotation.val ∘ vacancySO3Basis) = g.val
  have ha : (a.rotation.val ∘ vacancySO3Basis) = a.val := by
    funext i
    rw [Function.comp_apply]
    change a.rotation.val (EuclideanSpace.basisFun (Fin 3) ℝ i) = a.val i
    rw [EuclideanSpace.basisFun_apply]
    exact a.rotation_axis i
  rw [ha]
  rfl

private theorem vacancyRestClose_frameIsometry {n : ℕ} (L : Space3 ≃ₗᵢ[ℝ] Space3) (q : Shell n) :
    vacancyRestClose (vacancyShellIsometry L n q) = vacancyShellIsometry L (n + 1) (vacancyRestClose q) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [vacancyRestClose, Fin.snoc_last, vacancyShellIsometry_apply, map_neg, map_sum]
  · simp only [vacancyRestClose, Fin.snoc_castSucc, vacancyShellIsometry_apply]

private theorem vacancyRestRate_frameIsometry {n : ℕ} (c : Constants) (L : Space3 ≃ₗᵢ[ℝ] Space3)
    (u : VacancyDirection n) :
    vacancyRestRate c (vacancyDirectionIsometry L u) = vacancyRestRate c u := by
  change BH.Body.energy c (vacancyRestClose (vacancyShellIsometry L n u.val)) = _
  simp only [vacancyRestClose_frameIsometry, vacancyRestRate, BH.Body.energy, BH.frequency,
    vacancyShellIsometry_apply, L.norm_map]

private theorem vacancyRestAtEnergy_frameIsometry {n : ℕ} (c : Constants) (d : ℝ)
    (L : Space3 ≃ₗᵢ[ℝ] Space3) (u : VacancyDirection n) :
    vacancyRestAtEnergy c d (vacancyDirectionIsometry L u) =
      vacancyShellIsometry L (n + 1) (vacancyRestAtEnergy c d u) := by
  unfold vacancyRestAtEnergy
  rw [vacancyRestRate_frameIsometry, ← vacancyRestClose_frameIsometry, map_smul]
  rfl

/-- The actual zero-momentum Cartesian coarea fibre is rotation invariant. -/
theorem vacancyRestFibre_frameIsometry {n : ℕ} (c : Constants) (d : ℝ)
    (L : Space3 ≃ₗᵢ[ℝ] Space3) :
    Measure.map (vacancyShellIsometry L (n + 1)) (vacancyRestFibre c d) = vacancyRestFibre c d := by
  let J := vacancyShellIsometry L (n + 1)
  have hRate : Measurable (vacancyRestRate c (n := n)) := by
    unfold vacancyRestRate BH.Body.energy BH.frequency
    exact (continuous_finsetSum _ fun i _ => continuous_const.mul
      (((continuous_apply i).comp ((vacancyRestClose_continuous n).comp continuous_subtype_val)).norm)).measurable
  have hAt : Measurable (vacancyRestAtEnergy c (n := n) d) :=
    (vacancyRestClose_continuous n).measurable.comp
      ((measurable_const.div hRate).smul measurable_subtype_coe)
  have hD : Measurable (vacancyRestDensity c (n := n) d) := by
    unfold vacancyRestDensity
    exact (((measurable_const.div hRate).pow_const _).div hRate).ennreal_ofReal
  apply Measure.ext_of_lintegral
  intro f hf
  have hfJ : Measurable (fun k => f (J k)) := hf.comp J.continuous.measurable
  rw [lintegral_map hf J.continuous.measurable]
  simp only [vacancyRestFibre]
  have hfJAt : Measurable (fun u : VacancyDirection n => f (J (vacancyRestAtEnergy c d u))) :=
    hfJ.comp hAt
  have hfAt : Measurable (fun u : VacancyDirection n => f (vacancyRestAtEnergy c d u)) :=
    hf.comp hAt
  rw [lintegral_map hfJ hAt, lintegral_map hf hAt,
    lintegral_withDensity_eq_lintegral_mul _ hD hfJAt,
    lintegral_withDensity_eq_lintegral_mul _ hD hfAt]
  have hg : Measurable (fun u : VacancyDirection n =>
      vacancyRestDensity c d u * f (vacancyRestAtEnergy c d u)) := hD.mul hfAt
  simp only [Pi.mul_apply]
  rw [← (vacancyDirectionIsometry_measurePreserving L n).lintegral_comp hg]
  apply lintegral_congr
  intro u
  simp only [vacancyRestDensity, vacancyRestRate_frameIsometry,
    vacancyRestAtEnergy_frameIsometry, J]

/-- The shell frame extended by the identity outside its measurable carrier. -/
def vacancyShellFrameMatrix {m : ℕ} (k : Shell (m + 2)) : VacancySO3 :=
  if hk : k ∈ vacancyPhysicalFrameCarrier m then vacancyPhysicalFrameMatrix ⟨k, hk⟩ else 1

theorem vacancyShellFrameMatrix_measurable (m : ℕ) :
    Measurable (vacancyShellFrameMatrix (m := m)) :=
  (vacancyPhysicalFrameMatrix_measurable m).dite measurable_const (vacancyPhysicalFrameCarrier_measurable m)

theorem vacancyShellFrameMatrix_act {m : ℕ} {k : Shell (m + 2)}
    (hk : k ∈ vacancyPhysicalFrameCarrier m) (R : VacancyRotation)
    (π : Equiv.Perm (Fin (m + 2))) :
    vacancyShellFrameMatrix (vacancyAct R π k) =
      vacancySpatialRotationMatrix R * vacancyShellFrameMatrix k := by
  simp only [vacancyShellFrameMatrix, dite_eq_left hk, dite_eq_left (vacancyPhysicalFrameCarrier_act hk R π)]
  exact vacancyPhysicalFrameMatrix_act hk R π

/-- The frame pushforward of the measure restricted to a shell side. -/
def vacancyFrameMarginal {m : ℕ} (μ : Measure (Shell (m + 2))) (S : Set (Shell (m + 2))) :
    Measure VacancySO3 :=
  Measure.map vacancyShellFrameMatrix (μ.restrict S)

theorem vacancyFrameMarginal_univ {m : ℕ} (μ : Measure (Shell (m + 2))) (S : Set (Shell (m + 2))) :
    vacancyFrameMarginal μ S univ = μ S := by
  rw [vacancyFrameMarginal, Measure.map_apply (vacancyShellFrameMatrix_measurable m)
    MeasurableSet.univ, preimage_univ, Measure.restrict_apply_univ]

private theorem vacancyFrame_restrict_invariant {m : ℕ} (μ : Measure (Shell (m + 2)))
    {S : Set (Shell (m + 2))} (R : VacancyRotation)
    (hS : vacancyShellIsometry R.val (m + 2) ⁻¹' S = S)
    (hμ : Measure.map (vacancyShellIsometry R.val (m + 2)) μ = μ) :
    Measure.map (vacancyShellIsometry R.val (m + 2)) (μ.restrict S) = μ.restrict S := by
  let e := (vacancyShellIsometry R.val (m + 2)).toHomeomorph.toMeasurableEquiv
  change Measure.map e μ = μ at hμ
  change e ⁻¹' S = S at hS
  change Measure.map e (μ.restrict S) = μ.restrict S
  rw [← hS, ← e.restrict_map, hμ, hS]

/-- Any rotationally invariant measure on an invariant framed side has a left-invariant marginal. -/
theorem vacancyFrameMarginal_leftInvariant {m : ℕ} (μ : Measure (Shell (m + 2)))
    {S : Set (Shell (m + 2))} (hS : MeasurableSet S)
    (hframe : S ⊆ vacancyPhysicalFrameCarrier m)
    (hrot : ∀ R : VacancyRotation, vacancyShellIsometry R.val (m + 2) ⁻¹' S = S)
    (hμ : ∀ R : VacancyRotation, Measure.map (vacancyShellIsometry R.val (m + 2)) μ = μ) :
    Measure.IsMulLeftInvariant (vacancyFrameMarginal μ S) := by
  constructor
  intro g
  obtain ⟨R, rfl⟩ := vacancySpatialRotationMatrix_surjective g
  let J := vacancyShellIsometry R.val (m + 2)
  let Q := vacancySpatialRotationMatrix R
  let F := vacancyShellFrameMatrix (m := m)
  let ν := μ.restrict S
  have hF := vacancyShellFrameMatrix_measurable m
  have hJ := J.continuous.measurable
  have hae : (Q * ·) ∘ F =ᵐ[ν] F ∘ J := by
    filter_upwards [ae_restrict_mem (μ := μ) hS] with k hk
    exact (vacancyShellFrameMatrix_act (hframe hk) R (Equiv.refl _)).symm
  change Measure.map (Q * ·) (Measure.map F ν) = Measure.map F ν
  rw [Measure.map_map (measurable_const_mul Q) hF, Measure.map_congr hae, ← Measure.map_map hF hJ,
    vacancyFrame_restrict_invariant μ R (hrot R) (hμ R)]

theorem vacancyFrameMarginal_eq_smulHaar {m : ℕ} (μ : Measure (Shell (m + 2))) [IsFiniteMeasure μ]
    {S : Set (Shell (m + 2))} (hS : MeasurableSet S)
    (hframe : S ⊆ vacancyPhysicalFrameCarrier m)
    (hrot : ∀ R : VacancyRotation, vacancyShellIsometry R.val (m + 2) ⁻¹' S = S)
    (hμ : ∀ R : VacancyRotation, Measure.map (vacancyShellIsometry R.val (m + 2)) μ = μ) :
    vacancyFrameMarginal μ S = μ S • vacancySO3Haar := by
  let _ : Measure.IsMulLeftInvariant (vacancyFrameMarginal μ S) :=
    vacancyFrameMarginal_leftInvariant μ hS hframe hrot hμ
  let _ : IsFiniteMeasure (vacancyFrameMarginal μ S) :=
    (μ.restrict S).isFiniteMeasure_map vacancyShellFrameMatrix
  have h := Measure.haarMeasure_unique (vacancyFrameMarginal μ S) vacancySO3_univ
  change vacancyFrameMarginal μ S = vacancyFrameMarginal μ S univ • vacancySO3Haar at h
  rwa [vacancyFrameMarginal_univ] at h

private theorem VacancyFrameFamily.insertSide_rotation {m : ℕ} (F : VacancyFrameFamily m)
    (j : ℕ) (R : VacancyRotation) :
    vacancyShellIsometry R.val (m + 2) ⁻¹' (F.toVacancyOrbitFamily.insertSupport j).side =
      (F.toVacancyOrbitFamily.insertSupport j).side := by
  ext k
  change shape (vacancyAct R (Equiv.refl _) k) ∈ (F.patch j).side ↔ shape k ∈ (F.patch j).side
  rw [vacancyFrameShape_act]
  exact F.invariant j R (Equiv.refl _) (shape k)

private theorem VacancyFrameFamily.insertMate_rotation {m : ℕ} (F : VacancyFrameFamily m)
    (j : ℕ) (R : VacancyRotation) :
    vacancyShellIsometry R.val (m + 2) ⁻¹' (F.toVacancyOrbitFamily.insertSupport j).mate =
      (F.toVacancyOrbitFamily.insertSupport j).mate := by
  ext k
  change shape (vacancyAct R (Equiv.refl _) k) ∈ (fun y : Shell (m + 2) => -y) '' (F.patch j).side ↔
    shape k ∈ (fun y : Shell (m + 2) => -y) '' (F.patch j).side
  rw [vacancyFrameShape_act]
  exact F.toVacancyOrbitFamily.mate_invariant j R (Equiv.refl _) (shape k)

/-- The side and mate marginals on any finite rotationally invariant physical shell measure. -/
theorem VacancyFrameFamily.frameMarginal_eq_smulHaar {m : ℕ} (F : VacancyFrameFamily m) (j : ℕ)
    (μ : Measure (Shell (m + 2))) [IsFiniteMeasure μ]
    (hμ : ∀ R : VacancyRotation, Measure.map (vacancyShellIsometry R.val (m + 2)) μ = μ) :
    let P := F.toVacancyOrbitFamily.insertSupport j
    vacancyFrameMarginal μ P.side = μ P.side • vacancySO3Haar ∧
      vacancyFrameMarginal μ P.mate = μ P.mate • vacancySO3Haar := by
  let P := F.toVacancyOrbitFamily.insertSupport j
  have hs : P.side ⊆ vacancyPhysicalFrameCarrier m :=
    subset_union_left.trans (F.insertSupport_framed j)
  have ht : P.mate ⊆ vacancyPhysicalFrameCarrier m :=
    subset_union_right.trans (F.insertSupport_framed j)
  exact ⟨vacancyFrameMarginal_eq_smulHaar μ P.sideMeasured hs (F.insertSide_rotation j) hμ,
    vacancyFrameMarginal_eq_smulHaar μ P.mateMeasured ht (F.insertMate_rotation j) hμ⟩

/-- Under the fixed-energy Cartesian rest fibre, both framed sides have Haar rotation marginals. -/
theorem VacancyFrameFamily.restFrameMarginal {m : ℕ} (F : VacancyFrameFamily m) (j : ℕ)
    (c : Constants) {d : ℝ} (hd : 0 ≤ d) :
    let P := F.toVacancyOrbitFamily.insertSupport j
    let μ := vacancyRestFibre c (n := m + 1) d
    vacancyFrameMarginal μ P.side = μ P.side • vacancySO3Haar ∧
      vacancyFrameMarginal μ P.mate = μ P.mate • vacancySO3Haar := by
  let _ : IsFiniteMeasure (vacancyRestFibre c (n := m + 1) d) :=
    ⟨vacancyRestFibre_univ_lt_top c hd⟩
  exact F.frameMarginal_eq_smulHaar j _ (fun R => vacancyRestFibre_frameIsometry c d R.val)

/-- The same marginal for the zero-momentum slice of the canonical physical kernel. -/
theorem VacancyFrameFamily.physicalRestFrameMarginal {m : ℕ} (F : VacancyFrameFamily m) (j : ℕ)
    (c : Constants) (d : ℝ) :
    let P := F.toVacancyOrbitFamily.insertSupport j
    let μ := (vacancyPhysicalDisintegration c (m + 1)).atTotals (d, 0)
    vacancyFrameMarginal μ P.side = μ P.side • vacancySO3Haar ∧
      vacancyFrameMarginal μ P.mate = μ P.mate • vacancySO3Haar := by
  let _ : IsFiniteMeasure (vacancyMovingFibre c (n := m + 1) (d, 0)) :=
    ⟨vacancyMovingFibre_univ_lt_top c _⟩
  exact F.frameMarginal_eq_smulHaar j (vacancyMovingFibre c (d, 0))
    (fun R => by simpa only [vacancyIsometryTotals, map_zero] using
      vacancyMovingFibre_isometry (n := m + 1) c R.val (d, 0))

private theorem vacancyFrame_map_withDensity {m : ℕ} (μ : Measure (Shell (m + 2)))
    (R : VacancyRotation)
    (hμ : Measure.map (vacancyShellIsometry R.val (m + 2)) μ = μ) {w : Shell (m + 2) → ℝ≥0∞}
    (hw : Measurable w) (hrot : ∀ k, w (vacancyShellIsometry R.val (m + 2) k) = w k) :
    Measure.map (vacancyShellIsometry R.val (m + 2)) (μ.withDensity w) = μ.withDensity w := by
  let J := vacancyShellIsometry R.val (m + 2)
  have hJ := J.continuous.measurable
  have hpres : MeasurePreserving J μ μ := ⟨hJ, hμ⟩
  apply Measure.ext_of_lintegral
  intro f hf
  have hfJ : Measurable (fun k => f (J k)) := hf.comp hJ
  rw [lintegral_map hf hJ, lintegral_withDensity_eq_lintegral_mul _ hw hfJ,
    lintegral_withDensity_eq_lintegral_mul _ hw hf]
  have hprod : Measurable (fun k => w k * f k) := hw.mul hf
  simp only [Pi.mul_apply]
  rw [← hpres.lintegral_comp hprod]
  apply lintegral_congr
  intro k
  rw [hrot k]

/-- A bounded rotation-invariant weight changes only the total mass of the frame marginal. -/
theorem vacancyFrameMarginal_weighted {m : ℕ} (μ : Measure (Shell (m + 2))) [IsFiniteMeasure μ]
    {S : Set (Shell (m + 2))} (hS : MeasurableSet S) (hframe : S ⊆ vacancyPhysicalFrameCarrier m)
    (hrot : ∀ R : VacancyRotation, vacancyShellIsometry R.val (m + 2) ⁻¹' S = S)
    (hμ : ∀ R : VacancyRotation, Measure.map (vacancyShellIsometry R.val (m + 2)) μ = μ)
    {w : Shell (m + 2) → ℝ≥0∞} (hw : Measurable w) {B : ℝ≥0∞} (hB : B < ⊤)
    (hbound : ∀ k, w k ≤ B)
    (hwrot : ∀ (R : VacancyRotation) k, w (vacancyShellIsometry R.val (m + 2) k) = w k) :
    vacancyFrameMarginal (μ.withDensity w) S = (∫⁻ k in S, w k ∂μ) • vacancySO3Haar := by
  let _ : IsFiniteMeasure (μ.withDensity w) := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    apply (lintegral_mono hbound).trans_lt
    rw [lintegral_const]
    exact ENNReal.mul_lt_top hB (measure_lt_top μ univ)⟩
  have h := vacancyFrameMarginal_eq_smulHaar (μ.withDensity w) hS hframe hrot
    (fun R => vacancyFrame_map_withDensity μ R (hμ R) hw (hwrot R))
  rwa [withDensity_apply _ hS] at h

/-- Products of bounded invariant weights and measurable frame tests factor through Haar. -/
theorem vacancyFrame_lintegral_factor {m : ℕ} (μ : Measure (Shell (m + 2))) [IsFiniteMeasure μ]
    {S : Set (Shell (m + 2))} (hS : MeasurableSet S) (hframe : S ⊆ vacancyPhysicalFrameCarrier m)
    (hrot : ∀ R : VacancyRotation, vacancyShellIsometry R.val (m + 2) ⁻¹' S = S)
    (hμ : ∀ R : VacancyRotation, Measure.map (vacancyShellIsometry R.val (m + 2)) μ = μ)
    {w : Shell (m + 2) → ℝ≥0∞} (hw : Measurable w) {B : ℝ≥0∞} (hB : B < ⊤)
    (hbound : ∀ k, w k ≤ B)
    (hwrot : ∀ (R : VacancyRotation) k, w (vacancyShellIsometry R.val (m + 2) k) = w k)
    {f : VacancySO3 → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ k in S, w k * f (vacancyShellFrameMatrix k) ∂μ) =
      (∫⁻ k in S, w k ∂μ) * ∫⁻ g, f g ∂vacancySO3Haar := by
  have hfF : Measurable (fun k => f (vacancyShellFrameMatrix (m := m) k)) :=
    hf.comp (vacancyShellFrameMatrix_measurable m)
  calc
    _ = ∫⁻ k in S, f (vacancyShellFrameMatrix k) ∂μ.withDensity w := by
      rw [restrict_withDensity hS, lintegral_withDensity_eq_lintegral_mul _ hw hfF]
      rfl
    _ = ∫⁻ g, f g ∂vacancyFrameMarginal (μ.withDensity w) S :=
      (lintegral_map hf (vacancyShellFrameMatrix_measurable m)).symm
    _ = _ := by
      rw [vacancyFrameMarginal_weighted μ hS hframe hrot hμ hw hB hbound hwrot,
        lintegral_smul_measure, smul_eq_mul]

/-- Invariant shape weights factor through the Haar marginal on both canonical rest sides. -/
theorem VacancyFrameFamily.physicalRest_shapeWeighted {m : ℕ} (F : VacancyFrameFamily m) (j : ℕ)
    (c : Constants) (d : ℝ) {w : Shell (m + 2) → ℝ≥0∞} (hw : Measurable w)
    {B : ℝ≥0∞} (hB : B < ⊤) (hbound : ∀ y, w y ≤ B)
    (hwrot : ∀ (R : VacancyRotation) y, w (vacancyAct R (Equiv.refl _) y) = w y) :
    let P := F.toVacancyOrbitFamily.insertSupport j
    let μ := (vacancyPhysicalDisintegration c (m + 1)).atTotals (d, 0)
    let W := w ∘ shape
    vacancyFrameMarginal (μ.withDensity W) P.side = (∫⁻ k in P.side, W k ∂μ) • vacancySO3Haar ∧
      vacancyFrameMarginal (μ.withDensity W) P.mate = (∫⁻ k in P.mate, W k ∂μ) • vacancySO3Haar := by
  let P := F.toVacancyOrbitFamily.insertSupport j
  let μ := vacancyMovingFibre c (n := m + 1) (d, 0)
  let W := w ∘ shape
  let _ : IsFiniteMeasure μ := ⟨vacancyMovingFibre_univ_lt_top c _⟩
  have hμ (R : VacancyRotation) : Measure.map (vacancyShellIsometry R.val (m + 2)) μ = μ := by
    simpa only [μ, vacancyIsometryTotals, map_zero] using
      vacancyMovingFibre_isometry (n := m + 1) c R.val (d, 0)
  have hW : Measurable W := hw.comp (vacancyShape_measurable _)
  have hWrot (R : VacancyRotation) (k : Shell (m + 2)) :
      W (vacancyShellIsometry R.val (m + 2) k) = W k := by
    change w (shape (vacancyAct R (Equiv.refl _) k)) = w (shape k)
    rw [vacancyFrameShape_act, hwrot]
  have hs : P.side ⊆ vacancyPhysicalFrameCarrier m :=
    subset_union_left.trans (F.insertSupport_framed j)
  have ht : P.mate ⊆ vacancyPhysicalFrameCarrier m :=
    subset_union_right.trans (F.insertSupport_framed j)
  exact ⟨vacancyFrameMarginal_weighted μ P.sideMeasured hs (F.insertSide_rotation j) hμ
      hW hB (fun k => hbound (shape k)) hWrot,
    vacancyFrameMarginal_weighted μ P.mateMeasured ht (F.insertMate_rotation j) hμ
      hW hB (fun k => hbound (shape k)) hWrot⟩

end QG.Scalar.Binding
