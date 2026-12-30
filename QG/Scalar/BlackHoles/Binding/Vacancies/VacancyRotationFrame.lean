import QG.Scalar.BlackHoles.Binding.Vacancies.VacancyCoarea
import Mathlib.Analysis.Matrix.MeasurableSpace
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear

/-! An ordered spatial frame for regular vacancy shapes with a noncollinear leading pair. -/

noncomputable section

open Set Filter MeasureTheory QG.ScalarModel QG.Canonical.BindingRanges
open scoped BigOperators InnerProductSpace Matrix Topology Classical

namespace QG.Scalar.Binding

private def vacancyLengthSort {n : ℕ} (y : Shell n) : Equiv.Perm (Fin n) :=
  Tuple.sort fun i => ‖y i‖

private theorem vacancyLengthSort_ordered {n : ℕ} {y : Shell n} (hy : VacancyRegular y) :
    VacancyOrdered (y ∘ vacancyLengthSort y) := by
  refine (Tuple.monotone_sort fun i => ‖y i‖).strictMono_of_injective ?_
  intro i j h
  apply (vacancyLengthSort y).injective
  by_contra hne
  exact (hy.2.1 hne).1 h

private theorem vacancyLengthSort_unique {n : ℕ} {y : Shell n} {π : Equiv.Perm (Fin n)}
    (h : VacancyOrdered (y ∘ π)) : π = vacancyLengthSort y := by
  apply Tuple.eq_sort_iff.mpr
  exact ⟨h.monotone, fun i j hij he => (ne_of_lt (h hij) he).elim⟩

private theorem vacancyLengthSort_eventually_eq {n : ℕ} {y : Shell n} (hy : VacancyRegular y) :
    ∀ᶠ z in 𝓝 y, vacancyLengthSort z = vacancyLengthSort y := by
  let π := vacancyLengthSort y
  let U := ⋂ i : Fin n, ⋂ j : Fin n, ⋂ _ : i < j, {z : Shell n | ‖z (π i)‖ < ‖z (π j)‖}
  have ho : IsOpen U :=
    isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      isOpen_iInter_of_finite fun _ =>
        isOpen_lt (continuous_apply (π i)).norm (continuous_apply (π j)).norm
  have hU (z : Shell n) : z ∈ U ↔ VacancyOrdered (z ∘ π) := by
    simp [U, VacancyOrdered, StrictMono]
  filter_upwards [ho.mem_nhds ((hU y).mpr (vacancyLengthSort_ordered hy))] with z hz
  exact (vacancyLengthSort_unique ((hU z).mp hz)).symm

private theorem vacancyLengthSort_act {n : ℕ} {y : Shell n} (hy : VacancyRegular y)
    (R : VacancyRotation) (π : Equiv.Perm (Fin n)) :
    vacancyLengthSort (vacancyAct R π y) = (vacancyLengthSort y).trans π.symm := by
  symm
  apply vacancyLengthSort_unique
  intro i j hij
  change ‖vacancyAct R π y (((vacancyLengthSort y).trans π.symm) i)‖ <
    ‖vacancyAct R π y (((vacancyLengthSort y).trans π.symm) j)‖
  simp only [vacancyAct_norm, Equiv.trans_apply, Equiv.apply_symm_apply]
  exact vacancyLengthSort_ordered hy hij

@[simp] private theorem vacancyLengthSort_neg {n : ℕ} (y : Shell n) :
    vacancyLengthSort (-y) = vacancyLengthSort y := by
  simp [vacancyLengthSort]

/-- The two longest legs, in descending order. On regular shapes all lengths are distinct. -/
def vacancyLeadingLegs {m : ℕ} (y : Shell (m + 2)) : Space3 × Space3 :=
  let π := vacancyLengthSort y
  (y (π (Fin.last (m + 1))), y (π (Fin.last m).castSucc))

theorem vacancyLeadingLegs_spec {m : ℕ} {y : Shell (m + 2)} (hy : VacancyRegular y) :
    ∃ i j : Fin (m + 2), i ≠ j ∧ vacancyLeadingLegs y = (y i, y j) ∧
      (∀ k, k ≠ i → ‖y k‖ < ‖y i‖) ∧
      (∀ k, k ≠ i → k ≠ j → ‖y k‖ < ‖y j‖) := by
  let π := vacancyLengthSort y
  let i := Fin.last (m + 1)
  let j := (Fin.last m).castSucc
  have hji : j < i := by change m < m + 1; omega
  refine ⟨π i, π j, fun h => hji.ne (π.injective h).symm, rfl, ?_, ?_⟩
  · intro k hk
    obtain ⟨l, rfl⟩ := π.surjective k
    have hli : l < i := lt_of_le_of_ne (Fin.le_last l) (fun e => hk (congrArg π e))
    exact vacancyLengthSort_ordered hy hli
  · intro k hki hkj
    obtain ⟨l, rfl⟩ := π.surjective k
    have hli : l ≠ i := fun e => hki (congrArg π e)
    have hlj : l ≠ j := fun e => hkj (congrArg π e)
    have hl : l < j := by
      have hli' : l.val ≠ i.val := fun e => hli (Fin.ext e)
      have hlj' : l.val ≠ j.val := fun e => hlj (Fin.ext e)
      change l.val < m
      change l.val ≠ m + 1 at hli'
      change l.val ≠ m at hlj'
      omega
    exact vacancyLengthSort_ordered hy hl

private theorem vacancyLeadingLegs_continuousAt {m : ℕ} {y : Shell (m + 2)}
    (hy : VacancyRegular y) : ContinuousAt vacancyLeadingLegs y := by
  let π := vacancyLengthSort y
  have hc : Continuous (fun z : Shell (m + 2) =>
      (z (π (Fin.last (m + 1))), z (π (Fin.last m).castSucc))) :=
    (continuous_apply _).prodMk (continuous_apply _)
  apply hc.continuousAt.congr_of_eventuallyEq
  filter_upwards [vacancyLengthSort_eventually_eq hy] with z hz
  simp [vacancyLeadingLegs, hz, π]

private theorem vacancyLeadingLegs_act {m : ℕ} {y : Shell (m + 2)} (hy : VacancyRegular y)
    (R : VacancyRotation) (π : Equiv.Perm (Fin (m + 2))) :
    vacancyLeadingLegs (vacancyAct R π y) =
      (R.val (vacancyLeadingLegs y).1, R.val (vacancyLeadingLegs y).2) := by
  simp [vacancyLeadingLegs, vacancyLengthSort_act hy, vacancyAct]

@[simp] private theorem vacancyLeadingLegs_neg {m : ℕ} (y : Shell (m + 2)) :
    vacancyLeadingLegs (-y) = (-(vacancyLeadingLegs y).1, -(vacancyLeadingLegs y).2) := by
  simp [vacancyLeadingLegs]

private def vacancyFrameBasis : OrthonormalBasis (Fin 3) ℝ Space3 :=
  EuclideanSpace.basisFun (Fin 3) ℝ

private def vacancyFrameCross (u v : Space3) : Space3 :=
  WithLp.toLp 2 (crossProduct u.ofLp v.ofLp)

private theorem vacancyFrameCross_continuous :
    Continuous (fun uv : Space3 × Space3 => vacancyFrameCross uv.1 uv.2) := by
  have hc : Continuous (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) =>
      (crossProduct (R := ℝ)).toContinuousBilinearMap p.1 p.2) :=
    (crossProduct (R := ℝ)).toContinuousBilinearMap.continuous₂
  have hcoords : Continuous (WithLp.ofLp : Space3 → Fin 3 → ℝ) :=
    PiLp.continuous_ofLp 2 (fun _ : Fin 3 => ℝ)
  have hLp : Continuous (WithLp.toLp 2 : (Fin 3 → ℝ) → Space3) :=
    PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)
  exact hLp.comp (hc.comp ((hcoords.comp continuous_fst).prodMk (hcoords.comp continuous_snd)))

private theorem vacancyFrame_inner_eq_dot (u v : Space3) :
    ⟪u, v⟫_ℝ = u.ofLp ⬝ᵥ v.ofLp := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]

private theorem vacancyFrame_inner_cross (w u v : Space3) :
    ⟪w, vacancyFrameCross u v⟫_ℝ = vacancyFrameBasis.toBasis.det ![w, u, v] := by
  rw [vacancyFrame_inner_eq_dot]
  change w.ofLp ⬝ᵥ crossProduct u.ofLp v.ofLp = _
  rw [triple_product_eq_det, Module.Basis.det_apply, ← Matrix.det_transpose]
  congr 1
  ext i j
  fin_cases i <;> rfl

private theorem vacancyFrameCross_act (R : VacancyRotation) (u v : Space3) :
    vacancyFrameCross (R.val u) (R.val v) = R.val (vacancyFrameCross u v) := by
  apply ext_inner_left ℝ
  intro w
  obtain ⟨w, rfl⟩ := R.val.surjective w
  rw [R.val.inner_map_map, vacancyFrame_inner_cross, vacancyFrame_inner_cross]
  have he : ![R.val w, R.val u, R.val v] =
      (R.val.toLinearEquiv.toLinearMap ∘ ![w, u, v]) := by
    funext i
    fin_cases i <;> rfl
  rw [he, Module.Basis.det_comp, R.property, one_mul]

@[simp] private theorem vacancyFrameCross_neg_neg (u v : Space3) :
    vacancyFrameCross (-u) (-v) = vacancyFrameCross u v := by
  simp [vacancyFrameCross]

private def vacancyFrameResidual (u v : Space3) : Space3 :=
  let a := NormedSpace.normalize u
  v - ⟪a, v⟫_ℝ • a

private theorem vacancyFrame_normalize_continuousAt {u : Space3} (hu : u ≠ 0) :
    ContinuousAt NormedSpace.normalize u :=
  (continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.mpr hu)).smul continuousAt_id

private theorem vacancyFrameResidual_continuousAt {uv : Space3 × Space3} (hu : uv.1 ≠ 0) :
    ContinuousAt (fun p : Space3 × Space3 => vacancyFrameResidual p.1 p.2) uv := by
  have ha : ContinuousAt (fun p : Space3 × Space3 => NormedSpace.normalize p.1) uv :=
    (vacancyFrame_normalize_continuousAt hu).comp continuousAt_fst
  have hi : ContinuousAt (fun p : Space3 × Space3 => ⟪NormedSpace.normalize p.1, p.2⟫_ℝ) uv :=
    ha.inner continuousAt_snd
  exact continuousAt_snd.sub (hi.smul ha)

private theorem vacancyFrame_normalize_act (R : VacancyRotation) (u : Space3) :
    NormedSpace.normalize (R.val u) = R.val (NormedSpace.normalize u) := by
  simp only [NormedSpace.normalize, R.val.norm_map, map_smul]

private theorem vacancyFrameResidual_act (R : VacancyRotation) (u v : Space3) :
    vacancyFrameResidual (R.val u) (R.val v) = R.val (vacancyFrameResidual u v) := by
  simp only [vacancyFrameResidual, vacancyFrame_normalize_act, R.val.inner_map_map, map_sub, map_smul]

@[simp] private theorem vacancyFrameResidual_neg_neg (u v : Space3) :
    vacancyFrameResidual (-u) (-v) = -vacancyFrameResidual u v := by
  simp [vacancyFrameResidual, sub_eq_add_neg, add_comm]

private def vacancyAxes (u v : Space3) : Fin 3 → Space3 :=
  let a := NormedSpace.normalize u
  let b := NormedSpace.normalize (vacancyFrameResidual u v)
  ![a, b, vacancyFrameCross a b]

private theorem vacancyAxes_continuousAt {uv : Space3 × Space3}
    (hu : uv.1 ≠ 0) (hv : vacancyFrameResidual uv.1 uv.2 ≠ 0) :
    ContinuousAt (fun p : Space3 × Space3 => vacancyAxes p.1 p.2) uv := by
  have ha : ContinuousAt (fun p : Space3 × Space3 => NormedSpace.normalize p.1) uv :=
    (vacancyFrame_normalize_continuousAt hu).comp continuousAt_fst
  have hb : ContinuousAt (fun p : Space3 × Space3 =>
      NormedSpace.normalize (vacancyFrameResidual p.1 p.2)) uv :=
    (vacancyFrame_normalize_continuousAt hv).comp'
      (f := fun p : Space3 × Space3 => vacancyFrameResidual p.1 p.2)
      (vacancyFrameResidual_continuousAt hu)
  have hc := vacancyFrameCross_continuous.continuousAt.comp (ha.prodMk hb)
  apply continuousAt_pi.mpr
  intro i
  fin_cases i
  · exact ha
  · exact hb
  · exact hc

private theorem vacancyAxes_proper {u v : Space3} (hu : u ≠ 0)
    (hv : vacancyFrameResidual u v ≠ 0) :
    Orthonormal ℝ (vacancyAxes u v) ∧ vacancyFrameBasis.toBasis.det (vacancyAxes u v) = 1 := by
  let a := NormedSpace.normalize u
  let b := NormedSpace.normalize (vacancyFrameResidual u v)
  let c := vacancyFrameCross a b
  have ha : ‖a‖ = 1 := NormedSpace.norm_normalize hu
  have hb : ‖b‖ = 1 := NormedSpace.norm_normalize hv
  have haa : ⟪a, a⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, ha, one_pow]
  have hbb : ⟪b, b⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hb, one_pow]
  have hab : ⟪a, b⟫_ℝ = 0 := by
    change ⟪a, ‖vacancyFrameResidual u v‖⁻¹ • (v - ⟪a, v⟫_ℝ • a)⟫_ℝ = 0
    rw [real_inner_smul_right, inner_sub_right, real_inner_smul_right, haa, mul_one, sub_self, mul_zero]
  have hba : ⟪b, a⟫_ℝ = 0 := (real_inner_comm a b).trans hab
  have hac : ⟪a, c⟫_ℝ = 0 := by
    rw [vacancyFrame_inner_eq_dot]
    exact dot_self_cross a.ofLp b.ofLp
  have hbc : ⟪b, c⟫_ℝ = 0 := by
    rw [vacancyFrame_inner_eq_dot]
    exact dot_cross_self a.ofLp b.ofLp
  have hca : ⟪c, a⟫_ℝ = 0 := (real_inner_comm a c).trans hac
  have hcb : ⟪c, b⟫_ℝ = 0 := (real_inner_comm b c).trans hbc
  have hcc : ⟪c, c⟫_ℝ = 1 := by
    rw [vacancyFrame_inner_eq_dot]
    change crossProduct a.ofLp b.ofLp ⬝ᵥ crossProduct a.ofLp b.ofLp = 1
    rw [cross_dot_cross, ← vacancyFrame_inner_eq_dot, ← vacancyFrame_inner_eq_dot,
      ← vacancyFrame_inner_eq_dot, ← vacancyFrame_inner_eq_dot, haa, hbb, hab, hba]
    norm_num
  have hc : ‖c‖ = 1 := by
    rw [real_inner_self_eq_norm_sq] at hcc
    nlinarith [norm_nonneg c]
  change Orthonormal ℝ ![a, b, c] ∧ vacancyFrameBasis.toBasis.det ![a, b, c] = 1
  constructor
  · rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;> simp [ha, hb, hc, hab, hba, hac, hca, hbc, hcb]
  · rw [← vacancyFrame_inner_cross a b c, vacancyFrame_inner_eq_dot]
    change a.ofLp ⬝ᵥ crossProduct b.ofLp c.ofLp = 1
    rw [← triple_product_permutation c.ofLp a.ofLp b.ofLp]
    exact (vacancyFrame_inner_eq_dot c c).symm.trans hcc

/-- Ambient regular shapes on which the two leading legs span a plane. -/
def vacancyFrameCarrier (m : ℕ) : Set (Shell (m + 2)) :=
  {y | VacancyRegular y ∧ vacancyFrameResidual (vacancyLeadingLegs y).1 (vacancyLeadingLegs y).2 ≠ 0}

private theorem vacancyLeadingLeg_ne_zero {m : ℕ} {y : Shell (m + 2)}
    (hy : VacancyRegular y) : (vacancyLeadingLegs y).1 ≠ 0 :=
  norm_ne_zero_iff.mp (((by norm_num : (0 : ℝ) < 165 / 1000).trans
    (hy.1 ((vacancyLengthSort y) (Fin.last (m + 1)))).1).ne')

private theorem vacancyFrameResidual_ne_zero_iff {u v : Space3} (hu : u ≠ 0) :
    vacancyFrameResidual u v ≠ 0 ↔ LinearIndependent ℝ ![u, v] := by
  let a := NormedSpace.normalize u
  rw [LinearIndependent.pair_iff' hu]
  constructor
  · intro h r hr
    have hv : v = (r * ‖u‖) • a := by
      rw [← smul_smul, NormedSpace.norm_smul_normalize]
      exact hr.symm
    have ha : ⟪a, a⟫_ℝ = 1 := by
      rw [real_inner_self_eq_norm_sq, NormedSpace.norm_normalize hu, one_pow]
    apply h
    change v - ⟪a, v⟫_ℝ • a = 0
    rw [hv, real_inner_smul_right, ha, mul_one, sub_self]
  · intro h hz
    exact h (⟪a, v⟫_ℝ * ‖u‖⁻¹)
      ((smul_smul _ _ _).symm.trans (sub_eq_zero.mp hz).symm)

/-- Membership requires regularity and linear independence of the two longest legs. -/
theorem vacancyFrameCarrier_iff {m : ℕ} (y : Shell (m + 2)) :
    y ∈ vacancyFrameCarrier m ↔ VacancyRegular y ∧
      LinearIndependent ℝ ![(vacancyLeadingLegs y).1, (vacancyLeadingLegs y).2] := by
  constructor
  · intro h
    exact ⟨h.1, (vacancyFrameResidual_ne_zero_iff (vacancyLeadingLeg_ne_zero h.1)).mp h.2⟩
  · rintro ⟨h, hl⟩
    exact ⟨h, (vacancyFrameResidual_ne_zero_iff (vacancyLeadingLeg_ne_zero h)).mpr hl⟩

theorem vacancyFrameCarrier_isOpen (m : ℕ) : IsOpen (vacancyFrameCarrier m) := by
  apply isOpen_iff_mem_nhds.mpr
  intro y hy
  have hc := (vacancyFrameResidual_continuousAt (vacancyLeadingLeg_ne_zero hy.1)).comp
    (vacancyLeadingLegs_continuousAt hy.1)
  exact ((vacancyRegular_isOpen (m + 2)).eventually_mem hy.1).and
    (hc.eventually_ne hy.2)

theorem vacancyFrameCarrier_measurable (m : ℕ) : MeasurableSet (vacancyFrameCarrier m) :=
  (vacancyFrameCarrier_isOpen m).measurableSet

private theorem vacancyFrameRegular_act {n : ℕ} {y : Shell n}
    (hy : VacancyRegular y) (R : VacancyRotation) (π : Equiv.Perm (Fin n)) :
    VacancyRegular (vacancyAct R π y) := by
  refine ⟨fun i => by simpa using hy.1 (π i), ?_, ?_, ?_⟩
  · intro i j hij
    have h := hy.2.1 (π.injective.ne hij)
    refine ⟨by simpa using h.1, ?_⟩
    simp only [vacancyAct_norm]
    exact fun e => h.2 (R.val.injective (by simpa only [R.val.map_smul, vacancyAct] using e))
  · intro a ha
    exact (hy.2.2.1 (π ∘ a) (π.injective.comp ha)).map'
      R.val.toLinearEquiv.toLinearMap.toAffineMap R.val.injective
  · intro a ha
    exact (hy.2.2.2 (π ∘ a) (π.injective.comp ha)).map'
      R.val.toLinearEquiv.toLinearMap.toAffineMap R.val.injective

theorem vacancyFrameCarrier_act {m : ℕ} {y : Shell (m + 2)} (hy : y ∈ vacancyFrameCarrier m)
    (R : VacancyRotation) (π : Equiv.Perm (Fin (m + 2))) :
    vacancyAct R π y ∈ vacancyFrameCarrier m := by
  refine ⟨vacancyFrameRegular_act hy.1 R π, ?_⟩
  rw [vacancyLeadingLegs_act hy.1, vacancyFrameResidual_act]
  exact fun hz => hy.2 (R.val.injective (hz.trans (map_zero R.val).symm))

theorem vacancyFrameCarrier_neg {m : ℕ} {y : Shell (m + 2)} (hy : y ∈ vacancyFrameCarrier m) :
    -y ∈ vacancyFrameCarrier m := by
  refine ⟨vacancyRegular_neg hy.1, ?_⟩
  simpa only [vacancyLeadingLegs_neg, vacancyFrameResidual_neg_neg, neg_ne_zero] using hy.2

/-- Proper spatial frames with the Borel structure inherited from their three axes. -/
abbrev VacancyProperFrame :=
  {a : Fin 3 → Space3 // Orthonormal ℝ a ∧ vacancyFrameBasis.toBasis.det a = 1}

/-- Ordered Gram–Schmidt with the third axis fixed by the spatial orientation. -/
def vacancyRotationFrame {m : ℕ} (y : vacancyFrameCarrier m) : VacancyProperFrame :=
  ⟨vacancyAxes (vacancyLeadingLegs y.val).1 (vacancyLeadingLegs y.val).2,
    vacancyAxes_proper (vacancyLeadingLeg_ne_zero y.property.1) y.property.2⟩

theorem vacancyRotationFrame_continuous (m : ℕ) :
    Continuous (vacancyRotationFrame (m := m)) := by
  apply Continuous.subtype_mk
  rw [continuous_iff_continuousAt]
  intro y
  exact ((vacancyAxes_continuousAt (vacancyLeadingLeg_ne_zero y.property.1) y.property.2).comp
    (vacancyLeadingLegs_continuousAt y.property.1)).comp continuous_subtype_val.continuousAt

theorem vacancyRotationFrame_measurable (m : ℕ) : Measurable (vacancyRotationFrame (m := m)) :=
  (vacancyRotationFrame_continuous m).measurable

theorem vacancyRotationFrame_act {m : ℕ} {y : Shell (m + 2)} (hy : y ∈ vacancyFrameCarrier m)
    (R : VacancyRotation) (π : Equiv.Perm (Fin (m + 2))) :
    (vacancyRotationFrame ⟨vacancyAct R π y, vacancyFrameCarrier_act hy R π⟩).val =
      R.val ∘ (vacancyRotationFrame ⟨y, hy⟩).val := by
  change vacancyAxes (vacancyLeadingLegs (vacancyAct R π y)).1
    (vacancyLeadingLegs (vacancyAct R π y)).2 = _
  rw [vacancyLeadingLegs_act hy.1]
  funext i
  fin_cases i <;> simp [vacancyRotationFrame, vacancyAxes, vacancyFrameResidual_act,
    vacancyFrame_normalize_act, vacancyFrameCross_act]

/-- Inversion reverses the first two axes and fixes their cross product. -/
theorem vacancyRotationFrame_neg {m : ℕ} {y : Shell (m + 2)} (hy : y ∈ vacancyFrameCarrier m) :
    (vacancyRotationFrame ⟨-y, vacancyFrameCarrier_neg hy⟩).val =
      ![-(vacancyRotationFrame ⟨y, hy⟩).val 0, -(vacancyRotationFrame ⟨y, hy⟩).val 1,
        (vacancyRotationFrame ⟨y, hy⟩).val 2] := by
  change vacancyAxes (vacancyLeadingLegs (-y)).1 (vacancyLeadingLegs (-y)).2 = _
  rw [vacancyLeadingLegs_neg]
  funext i
  fin_cases i <;> simp [vacancyRotationFrame, vacancyAxes]

theorem vacancyFrameCarrier_perm {m : ℕ} {y : Shell (m + 2)} (hy : y ∈ vacancyFrameCarrier m)
    (π : Equiv.Perm (Fin (m + 2))) : y ∘ π ∈ vacancyFrameCarrier m :=
  vacancyFrameCarrier_act hy ⟨LinearIsometryEquiv.refl ℝ Space3, LinearMap.det_id⟩ π

theorem vacancyRotationFrame_perm {m : ℕ} {y : Shell (m + 2)} (hy : y ∈ vacancyFrameCarrier m)
    (π : Equiv.Perm (Fin (m + 2))) :
    vacancyRotationFrame ⟨y ∘ π, vacancyFrameCarrier_perm hy π⟩ = vacancyRotationFrame ⟨y, hy⟩ := by
  apply Subtype.ext
  exact vacancyRotationFrame_act hy ⟨LinearIsometryEquiv.refl ℝ Space3, LinearMap.det_id⟩ π

private def VacancyProperFrame.orthonormalBasis (a : VacancyProperFrame) :
    OrthonormalBasis (Fin 3) ℝ Space3 :=
  (basisOfOrthonormalOfCardEqFinrank a.property.1
    (by simp : Fintype.card (Fin 3) = Module.finrank ℝ Space3)).toOrthonormalBasis (by
      simpa only [coe_basisOfOrthonormalOfCardEqFinrank] using a.property.1)

@[simp] private theorem VacancyProperFrame.orthonormalBasis_apply (a : VacancyProperFrame)
    (i : Fin 3) : a.orthonormalBasis i = a.val i := by
  have h : (a.orthonormalBasis : Fin 3 → Space3) = a.val := by
    simp only [VacancyProperFrame.orthonormalBasis, Module.Basis.coe_toOrthonormalBasis,
      coe_basisOfOrthonormalOfCardEqFinrank]
  exact congrFun h i

/-- Interpret the orthonormal axes as a determinant-one isometry of physical space. -/
def VacancyProperFrame.rotation (a : VacancyProperFrame) : VacancyRotation := by
  let R := vacancyFrameBasis.equiv a.orthonormalBasis (Equiv.refl _)
  have hR : R.toLinearEquiv.toLinearMap ∘ vacancyFrameBasis.toBasis = a.val := by
    funext i
    change R (vacancyFrameBasis i) = a.val i
    simp only [R, OrthonormalBasis.equiv_apply_basis, Equiv.refl_apply,
      VacancyProperFrame.orthonormalBasis_apply]
  refine ⟨R, ?_⟩
  have h := a.property.2
  rw [← hR, Module.Basis.det_comp, Module.Basis.det_self, mul_one] at h
  exact h

theorem VacancyProperFrame.rotation_axis (a : VacancyProperFrame) (i : Fin 3) :
    a.rotation.val (axis i) = a.val i := by
  have hi : vacancyFrameBasis i = axis i := EuclideanSpace.basisFun_apply (Fin 3) ℝ i
  rw [← hi]
  simpa only [VacancyProperFrame.rotation, OrthonormalBasis.equiv_apply_basis, Equiv.refl_apply]
    using a.orthonormalBasis_apply i

theorem vacancyRotationFrame_rotation_act {m : ℕ} {y : Shell (m + 2)} (hy : y ∈ vacancyFrameCarrier m)
    (R : VacancyRotation) (π : Equiv.Perm (Fin (m + 2))) :
    (vacancyRotationFrame ⟨vacancyAct R π y, vacancyFrameCarrier_act hy R π⟩).rotation.val =
      (vacancyRotationFrame ⟨y, hy⟩).rotation.val.trans R.val := by
  apply vacancyFrameBasis.toBasis.ext_linearIsometryEquiv
  intro i
  have hi : vacancyFrameBasis.toBasis i = axis i := EuclideanSpace.basisFun_apply (Fin 3) ℝ i
  rw [hi]
  rw [LinearIsometryEquiv.trans_apply, VacancyProperFrame.rotation_axis, VacancyProperFrame.rotation_axis]
  exact congrFun (vacancyRotationFrame_act hy R π) i

/-- The rotation matrix with the three frame vectors as columns. -/
def VacancyProperFrame.matrix (a : VacancyProperFrame) : Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  refine ⟨vacancyFrameBasis.toBasis.toMatrix a.val, Matrix.mem_specialOrthogonalGroup_iff.mpr
    ⟨(Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mpr ?_, a.property.2⟩⟩
  ext i j
  change ((a.val i).ofLp ⬝ᵥ (a.val j).ofLp) = (1 : Matrix (Fin 3) (Fin 3) ℝ) i j
  rw [← vacancyFrame_inner_eq_dot, orthonormal_iff_ite.mp a.property.1, Matrix.one_apply]

theorem VacancyProperFrame.matrix_measurable : Measurable VacancyProperFrame.matrix := by
  apply Measurable.subtype_mk
  apply Measurable.of_eval_matrix
  intro i j
  change Measurable (fun a : VacancyProperFrame => (a.val j).ofLp i)
  exact ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i).measurable.comp
    ((measurable_pi_apply j).comp measurable_subtype_coe))

/-- The standard matrix of a proper physical rotation. -/
def vacancySpatialRotationMatrix (R : VacancyRotation) : Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  VacancyProperFrame.matrix ⟨R.val ∘ vacancyFrameBasis,
    vacancyFrameBasis.orthonormal.comp_linearIsometryEquiv R.val, by
      change vacancyFrameBasis.toBasis.det
        (R.val.toLinearEquiv.toLinearMap ∘ vacancyFrameBasis.toBasis) = 1
      rw [Module.Basis.det_comp, R.property, Module.Basis.det_self, mul_one]⟩

/-- Measurable (SO(3)) coordinate of the vacancy shape. -/
def vacancyRotationFrameMatrix {m : ℕ} (y : vacancyFrameCarrier m) :
    Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  (vacancyRotationFrame y).matrix

theorem vacancyRotationFrameMatrix_measurable (m : ℕ) :
    Measurable (vacancyRotationFrameMatrix (m := m)) :=
  VacancyProperFrame.matrix_measurable.comp (vacancyRotationFrame_measurable m)

theorem vacancyRotationFrameMatrix_act {m : ℕ} {y : Shell (m + 2)} (hy : y ∈ vacancyFrameCarrier m)
    (R : VacancyRotation) (π : Equiv.Perm (Fin (m + 2))) :
    vacancyRotationFrameMatrix ⟨vacancyAct R π y, vacancyFrameCarrier_act hy R π⟩ =
      vacancySpatialRotationMatrix R * vacancyRotationFrameMatrix ⟨y, hy⟩ := by
  apply Subtype.ext
  let b := vacancyFrameBasis.toBasis
  let a := (vacancyRotationFrame ⟨y, hy⟩).val
  change b.toMatrix (vacancyRotationFrame ⟨vacancyAct R π y, vacancyFrameCarrier_act hy R π⟩).val =
    _ * b.toMatrix a
  rw [vacancyRotationFrame_act hy]
  ext i j
  have h := congrFun (LinearMap.toMatrix_mulVec_repr b b R.val.toLinearEquiv.toLinearMap (a j)) i
  simpa only [LinearMap.toMatrix_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct,
    vacancySpatialRotationMatrix, VacancyProperFrame.matrix, Module.Basis.toMatrix, Function.comp_apply,
    LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv, OrthonormalBasis.coe_toBasis, a, b]
    using h.symm

/-- The half-turn about the third coordinate axis, expressed on frame coordinates. -/
def vacancyFrameHalfTurn : Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  let d : Fin 3 → ℝ := ![-1, -1, 1]
  refine ⟨Matrix.diagonal d, Matrix.mem_specialOrthogonalGroup_iff.mpr
    ⟨(Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mpr ?_, ?_⟩⟩
  · rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    fin_cases i <;> norm_num [d]
  · rw [Matrix.det_diagonal, Fin.prod_univ_three]
    norm_num [d]

/-- Physical inversion acts by right multiplication by the fixed proper half-turn. -/
theorem vacancyRotationFrameMatrix_neg {m : ℕ} {y : Shell (m + 2)} (hy : y ∈ vacancyFrameCarrier m) :
    vacancyRotationFrameMatrix ⟨-y, vacancyFrameCarrier_neg hy⟩ =
      vacancyRotationFrameMatrix ⟨y, hy⟩ * vacancyFrameHalfTurn := by
  apply Subtype.ext
  let b := vacancyFrameBasis.toBasis
  let a := (vacancyRotationFrame ⟨y, hy⟩).val
  change b.toMatrix (vacancyRotationFrame ⟨-y, vacancyFrameCarrier_neg hy⟩).val =
    b.toMatrix a * Matrix.diagonal ![-1, -1, 1]
  rw [vacancyRotationFrame_neg hy]
  ext i j
  rw [Matrix.mul_diagonal]
  fin_cases j <;> simp [Module.Basis.toMatrix, a]

private theorem vacancyFrameShape_isometry_perm {n : ℕ}
    (L : Space3 ≃ₗᵢ[ℝ] Space3) (π : Equiv.Perm (Fin n)) (k : Shell n) :
    shape (fun i => L (k (π i))) = fun i => L (shape k (π i)) := by
  have hc : centred (fun i => L (k (π i))) = fun i => L (centred k (π i)) := by
    funext i
    simp only [centred, map_sub, map_smul, map_sum]
    rw [Equiv.sum_comp π (fun j => L (k j))]
  funext i
  simp only [shape, hc, L.norm_map, map_smul]
  rw [Equiv.sum_comp π (fun j => ‖centred k j‖)]

theorem vacancyFrameShape_act {n : ℕ} (R : VacancyRotation) (π : Equiv.Perm (Fin n)) (k : Shell n) :
    shape (vacancyAct R π k) = vacancyAct R π (shape k) :=
  vacancyFrameShape_isometry_perm R.val π k

theorem vacancyFrameShape_neg {n : ℕ} (k : Shell n) : shape (-k) = -shape k :=
  vacancyFrameShape_isometry_perm (LinearIsometryEquiv.neg ℝ (E := Space3)) (Equiv.refl _) k

/-- The shell on which the centred, normalized physical shape has a frame. -/
def vacancyPhysicalFrameCarrier (m : ℕ) : Set (Shell (m + 2)) :=
  shape ⁻¹' vacancyFrameCarrier m

theorem vacancyPhysicalFrameCarrier_measurable (m : ℕ) :
    MeasurableSet (vacancyPhysicalFrameCarrier m) :=
  (vacancyFrameCarrier_measurable m).preimage (vacancyShape_measurable _)

def vacancyPhysicalFrameMatrix {m : ℕ} (k : vacancyPhysicalFrameCarrier m) :
    Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  vacancyRotationFrameMatrix ⟨shape k.val, k.property⟩

theorem vacancyPhysicalFrameMatrix_measurable (m : ℕ) :
    Measurable (vacancyPhysicalFrameMatrix (m := m)) :=
  (vacancyRotationFrameMatrix_measurable m).comp
    (((vacancyShape_measurable _).comp measurable_subtype_coe).subtype_mk)

theorem vacancyPhysicalFrameCarrier_act {m : ℕ} {k : Shell (m + 2)}
    (hk : k ∈ vacancyPhysicalFrameCarrier m) (R : VacancyRotation) (π : Equiv.Perm (Fin (m + 2))) :
    vacancyAct R π k ∈ vacancyPhysicalFrameCarrier m := by
  change shape (vacancyAct R π k) ∈ vacancyFrameCarrier m
  rw [vacancyFrameShape_act]
  exact vacancyFrameCarrier_act hk R π

theorem vacancyPhysicalFrameCarrier_neg {m : ℕ} {k : Shell (m + 2)}
    (hk : k ∈ vacancyPhysicalFrameCarrier m) : -k ∈ vacancyPhysicalFrameCarrier m := by
  change shape (-k) ∈ vacancyFrameCarrier m
  rw [vacancyFrameShape_neg]
  exact vacancyFrameCarrier_neg hk

theorem vacancyPhysicalFrameMatrix_act {m : ℕ} {k : Shell (m + 2)}
    (hk : k ∈ vacancyPhysicalFrameCarrier m) (R : VacancyRotation) (π : Equiv.Perm (Fin (m + 2))) :
    vacancyPhysicalFrameMatrix ⟨vacancyAct R π k, vacancyPhysicalFrameCarrier_act hk R π⟩ =
      vacancySpatialRotationMatrix R * vacancyPhysicalFrameMatrix ⟨k, hk⟩ := by
  change vacancyRotationFrameMatrix ⟨shape (vacancyAct R π k), _⟩ =
    vacancySpatialRotationMatrix R * vacancyRotationFrameMatrix ⟨shape k, hk⟩
  have he : (⟨shape (vacancyAct R π k), vacancyPhysicalFrameCarrier_act hk R π⟩ :
      vacancyFrameCarrier m) = ⟨vacancyAct R π (shape k), vacancyFrameCarrier_act hk R π⟩ :=
    Subtype.ext (vacancyFrameShape_act R π k)
  rw [he]
  exact vacancyRotationFrameMatrix_act hk R π

theorem vacancyPhysicalFrameMatrix_neg {m : ℕ} {k : Shell (m + 2)}
    (hk : k ∈ vacancyPhysicalFrameCarrier m) :
    vacancyPhysicalFrameMatrix ⟨-k, vacancyPhysicalFrameCarrier_neg hk⟩ =
      vacancyPhysicalFrameMatrix ⟨k, hk⟩ * vacancyFrameHalfTurn := by
  change vacancyRotationFrameMatrix ⟨shape (-k), _⟩ =
    vacancyRotationFrameMatrix ⟨shape k, hk⟩ * vacancyFrameHalfTurn
  have he : (⟨shape (-k), vacancyPhysicalFrameCarrier_neg hk⟩ : vacancyFrameCarrier m) =
      ⟨-shape k, vacancyFrameCarrier_neg hk⟩ := Subtype.ext (vacancyFrameShape_neg k)
  rw [he]
  exact vacancyRotationFrameMatrix_neg hk

end QG.Scalar.Binding
