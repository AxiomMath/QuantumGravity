import QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonGauge
import QG.Scalar.BlackHoles.Microscopic.Partners.PartnerPhysicalRotation
import QG.Scalar.BlackHoles.Binding.Vacancies.VacancyRotationFrame

/-! Reading the orientation and the 41 gauge coordinates of a centred
ordered polygon. The perimeter gives its scale before any energy read. -/

noncomputable section

open Set MeasureTheory QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open scoped Classical InnerProductSpace Matrix Topology

namespace QG.Scalar.Microscopic.PhysicalPolygonFrame

open QG.Canonical.PolygonView QG.Scalar.Binding

open private vacancyAxes vacancyAxes_proper
  vacancyFrameResidual vacancyFrameResidual_act vacancyFrame_normalize_act
  vacancyFrameCross vacancyFrameCross_act vacancyFrameCross_continuous
  from QG.Scalar.BlackHoles.Binding.Vacancies.VacancyRotationFrame
open private spatialFrame spatialFrame_inner from QG.Scalar.BlackHoles.Microscopic.Partners.PartnerPhysicalRotation

/-- Columns of a triad, with the spatial coordinates as row indices. -/
def columns (a : Fin 3 → Space3) : Mat3 := fun i j => a j i

/-- The determinant of the first three centred legs tests the mirror sign. -/
def orientation (k : Order) : ℝ :=
  (columns (fun i => k (i.castAdd 13))).det

/-- Apply the sign convention of the canonical body gauge. -/
def signCorrect (mirror : Bool) (k : Order) : Order := if mirror then -k else k

@[simp] theorem signCorrect_involutive (b : Bool) (k : Order) :
    signCorrect b (signCorrect b k) = k := by cases b <;> simp [signCorrect]

def mirrorSign (k : Order) : Bool := decide (orientation k < 0)

/-- The common physical scale is the perimeter of the centred legs. -/
def scale (k : Order) : ℝ := ∑ j, ‖k j‖

/-- Forward map on the centred variables. -/
def centered (g : Mat3) (ρ : ℝ) (y : Order) : Order :=
  fun j => ρ • rotate g (y j)

private theorem rotate_eq (g : Mat3) (v : Space3) :
    rotate g v = g.toEuclideanLin v := rfl

private def asRotation (g : Mat3) (hg : spinFrame g) : VacancyRotation := by
  refine ⟨{ spatialFrame g hg with norm_map' := ?_ }, ?_⟩
  · intro v
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, spatialFrame_inner]
  · change LinearMap.det g.toEuclideanLin = 1
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.det_toLin, hg.2]

private theorem asRotation_apply (g : Mat3) (hg : spinFrame g) (v : Space3) :
    (asRotation g hg).val v = rotate g v := rfl

private theorem rotate_columns (g : Mat3) (a : Fin 3 → Space3) :
    columns (fun j => rotate g (a j)) = g * columns a := by
  ext i j
  rfl

private theorem columns_smul (ρ : ℝ) (a : Fin 3 → Space3) :
    columns (fun j => ρ • a j) = ρ • columns a := rfl

theorem orientation_centered {g : Mat3} (hg : spinFrame g) (ρ : ℝ) (y : Order) :
    orientation (centered g ρ y) = ρ ^ 3 * orientation y := by
  unfold orientation centered
  rw [columns_smul, rotate_columns, Matrix.det_smul, Matrix.det_mul, hg.2, one_mul]
  rfl

private theorem orientation_neg (y : Order) : orientation (-y) = -orientation y := by
  have h : columns (fun i => (-y) (i.castAdd 13)) = -columns (fun i => y (i.castAdd 13)) := rfl
  unfold orientation
  rw [h, Matrix.det_neg]
  norm_num

private theorem orientation_formula (y : Order) :
    orientation y = y 0 0 * y 1 1 * y 2 2 - y 0 0 * y 2 1 * y 1 2 -
      y 1 0 * y 0 1 * y 2 2 + y 1 0 * y 2 1 * y 0 2 +
      y 2 0 * y 0 1 * y 1 2 - y 2 0 * y 1 1 * y 0 2 := by
  rw [orientation, Matrix.det_fin_three]
  rfl

theorem orientation_pos {y : Order} (h : bodyGauge false y) : 0 < orientation y := by
  change y 0 1 = 0 ∧ y 0 2 = 0 ∧ 0 < y 0 0 ∧ y 1 2 = 0 ∧ 0 < y 1 1 ∧ 0 < y 2 2 at h
  have he : orientation y = y 0 0 * y 1 1 * y 2 2 := by
    simp [orientation_formula, h.1, h.2.1, h.2.2.2.1]
  rw [he]
  exact mul_pos (mul_pos h.2.2.1 h.2.2.2.2.1) h.2.2.2.2.2

theorem mirrorSign_centered {g : Mat3} (hg : spinFrame g) {ρ : ℝ} (hρ : 0 < ρ)
    {b : Bool} {y : Order} (h : bodyGauge b y) : mirrorSign (centered g ρ y) = b := by
  have hy : bodyGauge false (signCorrect b y) := h
  have hp := orientation_pos hy
  rw [mirrorSign, orientation_centered hg]
  cases b
  · change 0 < orientation y at hp
    exact decide_eq_false (not_lt.mpr (mul_pos (pow_pos hρ 3) hp).le)
  · change 0 < orientation (-y) at hp
    rw [orientation_neg] at hp
    exact decide_eq_true (mul_neg_of_pos_of_neg (pow_pos hρ 3) (neg_pos.mp hp))

private def frameFromPair (p : Space3 × Space3) : Mat3 := columns (vacancyAxes p.1 p.2)

private def firstPair (k : Order) : Space3 × Space3 := (k 0, k 1)

/-- Undo the spatial sign before applying ordered Gram–Schmidt to the first pair. -/
def frame (k : Order) : Mat3 := frameFromPair (firstPair (signCorrect (mirrorSign k) k))

/-- A nonzero oriented triple gives a proper frame on either mirror branch. -/
theorem frame_proper {k : Order} (hk : orientation k ≠ 0) : spinFrame (frame k) := by
  let u := signCorrect (mirrorSign k) k
  have hu : orientation u ≠ 0 := by
    cases hb : mirrorSign k
    · simpa [u, hb, signCorrect] using hk
    · simpa [u, hb, signCorrect, orientation_neg] using hk
  have h0 : u 0 ≠ 0 := by
    intro h
    apply hu
    rw [orientation_formula, h]
    simp
  have h1 : vacancyFrameResidual (u 0) (u 1) ≠ 0 := by
    intro h
    let c := ⟪NormedSpace.normalize (u 0), u 1⟫_ℝ * ‖u 0‖⁻¹
    have he : u 1 = c • u 0 := by
      change u 1 - ⟪NormedSpace.normalize (u 0), u 1⟫_ℝ • NormedSpace.normalize (u 0) = 0 at h
      simpa only [c, NormedSpace.normalize, smul_smul] using sub_eq_zero.mp h
    have hcoord (i : Fin 3) : u 1 i = c * u 0 i := by
      rw [he]
      rfl
    apply hu
    rw [orientation_formula, hcoord 0, hcoord 1, hcoord 2]
    ring
  let a : VacancyProperFrame := ⟨vacancyAxes (u 0) (u 1), vacancyAxes_proper h0 h1⟩
  have hm : (a.matrix : Mat3) = frame k := rfl
  rw [← hm]
  have ha := Matrix.mem_specialOrthogonalGroup_iff.mp a.matrix.property
  exact ⟨(Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp ha.1, ha.2⟩

private theorem axis_coords (i j : Fin 3) : axis i j = if i = j then 1 else 0 := by
  unfold axis EuclideanSpace.single
  rw [PiLp.single_apply]
  by_cases h : i = j
  · subst j
    rfl
  · rw [ite_eq_right (fun he : j = i => h he.symm), ite_eq_right h]

private theorem axis_norm (i : Fin 3) : ‖axis i‖ = 1 := by
  simp [axis]

private theorem normalize_axis_smul {a : ℝ} (ha : 0 < a) (i : Fin 3) :
    NormedSpace.normalize (a • axis i) = axis i := by
  rw [NormedSpace.normalize_smul_of_pos ha, NormedSpace.normalize, axis_norm, inv_one, one_smul]

private theorem axes_body {y : Order} (h : bodyGauge false y) :
    vacancyAxes (y 0) (y 1) = axis := by
  change y 0 1 = 0 ∧ y 0 2 = 0 ∧ 0 < y 0 0 ∧ y 1 2 = 0 ∧ 0 < y 1 1 ∧ 0 < y 2 2 at h
  have h0 : y 0 = (y 0 0) • axis 0 := by
    ext i
    fin_cases i <;> simp [axis_coords, PiLp.smul_apply, h.1, h.2.1]
  have h1 : y 1 = (y 1 0) • axis 0 + (y 1 1) • axis 1 := by
    ext i
    fin_cases i <;> simp [axis_coords, PiLp.smul_apply, PiLp.add_apply, h.2.2.2.1]
  have ha : NormedSpace.normalize (y 0) = axis 0 := by
    nth_rw 1 [h0]
    exact normalize_axis_smul h.2.2.1 _
  have hb : vacancyFrameResidual (y 0) (y 1) = (y 1 1) • axis 1 := by
    unfold vacancyFrameResidual
    rw [ha]
    have hi : ⟪axis 0, y 1⟫_ℝ = y 1 0 := by
      simp [axis, EuclideanSpace.inner_single_left]
    change y 1 - ⟪axis 0, y 1⟫_ℝ • axis 0 = _
    rw [hi]
    nth_rw 1 [h1]
    abel
  have hc : vacancyFrameCross (axis 0) (axis 1) = axis 2 := by
    ext i
    fin_cases i <;> norm_num [vacancyFrameCross, crossProduct, axis_coords]
  unfold vacancyAxes
  simp only [ha, hb, normalize_axis_smul h.2.2.2.2.1, hc]
  funext i
  fin_cases i <;> rfl

private theorem axes_smul {ρ : ℝ} (hρ : 0 < ρ) (u v : Space3) :
    vacancyAxes (ρ • u) (ρ • v) = vacancyAxes u v := by
  have h : vacancyFrameResidual (ρ • u) (ρ • v) = ρ • vacancyFrameResidual u v := by
    simp only [vacancyFrameResidual, NormedSpace.normalize_smul_of_pos hρ,
      real_inner_smul_right, smul_sub, smul_smul]
  simp only [vacancyAxes, h, NormedSpace.normalize_smul_of_pos hρ]

private theorem axes_rotate (R : VacancyRotation) (u v : Space3) :
    vacancyAxes (R.val u) (R.val v) = R.val ∘ vacancyAxes u v := by
  funext i
  fin_cases i <;> simp [vacancyAxes, vacancyFrameResidual_act,
    vacancyFrame_normalize_act, vacancyFrameCross_act]

private theorem rotate_axis (g : Mat3) (j i : Fin 3) : rotate g (axis j) i = g i j := by
  change ∑ k, g i k * axis j k = g i j
  simp [axis_coords, mul_ite]

private theorem signCorrect_centered (b : Bool) (g : Mat3) (ρ : ℝ) (y : Order) :
    signCorrect b (centered g ρ y) = centered g ρ (signCorrect b y) := by
  funext j
  cases b
  · rfl
  · change -(ρ • rotate g (y j)) = ρ • rotate g (-(y j))
    rw [rotate_eq, rotate_eq, map_neg, smul_neg]

theorem frame_centered {g : Mat3} (hg : spinFrame g) {ρ : ℝ} (hρ : 0 < ρ)
    {b : Bool} {y : Order} (h : bodyGauge b y) : frame (centered g ρ y) = g := by
  have hy : bodyGauge false (signCorrect b y) := h
  unfold frame frameFromPair firstPair
  rw [mirrorSign_centered hg hρ h, signCorrect_centered]
  simp only [centered]
  rw [axes_smul hρ, ← asRotation_apply g hg, ← asRotation_apply g hg, axes_rotate, axes_body hy]
  ext i j
  change rotate g (axis j) i = g i j
  exact rotate_axis g j i

theorem scale_centered {g : Mat3} (hg : spinFrame g) {ρ : ℝ} (hρ : 0 < ρ)
    {y : Order} (hy : ∑ j, ‖y j‖ = 1) : scale (centered g ρ y) = ρ := by
  simp only [scale, centered, norm_smul, Real.norm_of_nonneg hρ.le, ← asRotation_apply g hg,
    LinearIsometryEquiv.norm_map, ← Finset.mul_sum, hy, mul_one]

/-- The perimeter-one signed polygon in body coordinates. -/
def normalizedBody (k : Order) : Order :=
  (scale k)⁻¹ • fun j => rotate (frame k).transpose (k j)

theorem normalizedBody_centered {g : Mat3} (hg : spinFrame g) {ρ : ℝ} (hρ : 0 < ρ)
    {b : Bool} {y : Order} (h : bodyGauge b y) (hy : ∑ j, ‖y j‖ = 1) :
    normalizedBody (centered g ρ y) = y := by
  rw [normalizedBody, frame_centered hg hρ h, scale_centered hg hρ hy]
  funext j
  simp only [Pi.smul_apply, centered, rotate_eq, map_smul, smul_smul,
    inv_mul_cancel₀ hρ.ne', one_smul]
  change (g.transpose.toEuclideanLin.comp g.toEuclideanLin) (y j) = y j
  rw [← Matrix.toLpLin_mul_same, hg.1, Matrix.toLpLin_one, LinearMap.id_apply]

/-- The 41 coordinates on the nonmirror member of the paired charts. -/
def coordinates (k : Order) : Shape41 :=
  PhysicalPolygonGauge.inverse (signCorrect (mirrorSign k) (normalizedBody k))

theorem coordinates_centered {g : Mat3} (hg : spinFrame g) {ρ : ℝ} (hρ : 0 < ρ)
    {b : Bool} {y : Order} (h : bodyGauge b y) (hy : ∑ j, ‖y j‖ = 1) :
    coordinates (centered g ρ y) = PhysicalPolygonGauge.inverse (signCorrect b y) := by
  rw [coordinates, mirrorSign_centered hg hρ h, normalizedBody_centered hg hρ h hy]

theorem normalize_coordinates_centered {g : Mat3} (hg : spinFrame g) {ρ : ℝ} (hρ : 0 < ρ)
    {b : Bool} {y : Order} (h : bodyGauge b y) (hclosed : ∑ j, y j = 0)
    (hunit : ∑ j, ‖y j‖ = 1) :
    PhysicalPolygonGauge.normalize (coordinates (centered g ρ y)) = signCorrect b y := by
  rw [coordinates_centered hg hρ h hunit]
  apply PhysicalPolygonGauge.normalize_inverse _ (show bodyGauge false (signCorrect b y) from h)
  · cases b <;> simp [signCorrect, Finset.sum_neg_distrib, hclosed]
  · cases b <;> simp [signCorrect, hunit]

private theorem continuous_columns : Continuous columns := by
  unfold columns
  exact continuous_pi fun i => continuous_pi fun j =>
    (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i).comp (continuous_apply j)

theorem orientation_continuous : Continuous orientation :=
  (continuous_columns.comp (continuous_pi fun i => continuous_apply (i.castAdd 13))).matrix_det

theorem mirrorSign_measurable : Measurable mirrorSign := by
  have h : MeasurableSet {k : Order | orientation k < 0} :=
    measurableSet_lt orientation_continuous.measurable measurable_const
  have he : mirrorSign = fun k => if orientation k < 0 then true else false := by
    funext k
    by_cases hk : orientation k < 0 <;> simp [mirrorSign, hk]
  rw [he]
  exact Measurable.ite h measurable_const measurable_const

private theorem signCorrect_measurable {α : Type*} [MeasurableSpace α]
    {b : α → Bool} {f : α → Order} (hb : Measurable b) (hf : Measurable f) :
    Measurable (fun x => signCorrect (b x) (f x)) := by
  exact Measurable.ite (hb (measurableSet_singleton true)) hf.neg hf

private theorem axes_measurable : Measurable (fun p : Space3 × Space3 => vacancyAxes p.1 p.2) := by
  have hn : Measurable (NormedSpace.normalize : Space3 → Space3) :=
    measurable_norm.inv.smul measurable_id
  have ha := hn.comp (measurable_fst : Measurable (Prod.fst : Space3 × Space3 → Space3))
  have hi : Continuous (fun p : Space3 × Space3 => ⟪p.1, p.2⟫_ℝ) :=
    continuous_fst.inner continuous_snd
  have hr : Measurable (fun p : Space3 × Space3 => vacancyFrameResidual p.1 p.2) :=
    measurable_snd.sub ((hi.measurable.comp (ha.prodMk measurable_snd)).smul ha)
  have hb := hn.comp hr
  have hc := vacancyFrameCross_continuous.measurable.comp (ha.prodMk hb)
  apply measurable_pi_iff.mpr
  intro i
  fin_cases i
  · exact ha
  · exact hb
  · exact hc

private theorem frameFromPair_measurable : Measurable frameFromPair :=
  continuous_columns.measurable.comp axes_measurable

private theorem firstPair_measurable : Measurable firstPair :=
  (measurable_pi_apply (0 : Fin 16)).prodMk (measurable_pi_apply (1 : Fin 16))

theorem frame_measurable : Measurable frame := by
  have h : Measurable (fun k : Order => signCorrect (mirrorSign k) k) :=
    signCorrect_measurable mirrorSign_measurable measurable_id
  exact frameFromPair_measurable.comp (firstPair_measurable.comp h)

theorem scale_continuous : Continuous scale :=
  continuous_finsetSum _ fun j _ => (continuous_apply j).norm

private theorem continuous_rotate : Continuous (fun p : Mat3 × Space3 => rotate p.1 p.2) := by
  unfold rotate Matrix.mulVec dotProduct
  apply (PiLp.continuous_toLp 2 _).comp
  exact continuous_pi fun i => continuous_finsetSum _ fun j _ => by fun_prop

theorem normalizedBody_measurable : Measurable normalizedBody := by
  have hg : Measurable (fun k => (frame k).transpose) := by
    apply Measurable.of_eval_matrix
    intro i j
    exact (measurable_pi_apply i).comp ((measurable_pi_apply j).comp frame_measurable)
  have h : Measurable (fun k : Order => fun j => rotate (frame k).transpose (k j)) :=
    measurable_pi_iff.mpr fun j =>
      continuous_rotate.measurable.comp (hg.prodMk (measurable_pi_apply j))
  exact scale_continuous.measurable.inv.smul h

theorem coordinates_measurable : Measurable coordinates := by
  have h : Measurable (PhysicalPolygonGauge.inverse : Order → Shape41) := by
    have h0 : Measurable (fun y : Order => y 0 0) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0).measurable.comp (measurable_pi_apply 0)
    exact h0.inv.smul (PhysicalPolygonGauge.contDiff_readRaw 0).continuous.measurable
  exact h.comp (signCorrect_measurable mirrorSign_measurable normalizedBody_measurable)

/-- The derived frame, mirror bit, scale, and 41 coordinates form one
measurable function of ordered centred legs. -/
def read (k : Order) : Mat3 × Bool × ℝ × Shape41 :=
  (frame k, mirrorSign k, scale k, coordinates k)

theorem read_measurable : Measurable read :=
  frame_measurable.prodMk (mirrorSign_measurable.prodMk
    (scale_continuous.measurable.prodMk coordinates_measurable))

theorem read_centered {g : Mat3} (hg : spinFrame g) {ρ : ℝ} (hρ : 0 < ρ)
    {b : Bool} {y : Order} (h : bodyGauge b y) (hy : ∑ j, ‖y j‖ = 1) :
    read (centered g ρ y) = (g, b, ρ, PhysicalPolygonGauge.inverse (signCorrect b y)) := by
  simp only [read, frame_centered hg hρ h, mirrorSign_centered hg hρ h,
    scale_centered hg hρ hy, coordinates_centered hg hρ h hy]

theorem read_shape {g : Mat3} (hg : spinFrame g) {ρ : ℝ} (hρ : 0 < ρ) (b : Bool)
    {z : Shape41} (hz : z ∈ PhysicalPolygonGauge.patch) :
    read (centered g ρ (signCorrect b (PhysicalPolygonGauge.normalize z))) = (g, b, ρ, z) := by
  have hgauge : bodyGauge b (signCorrect b (PhysicalPolygonGauge.normalize z)) := by
    have h := (PhysicalPolygonGauge.patch_regular hz).1
    cases b <;> simpa [bodyGauge, signCorrect] using h
  have hunit : ∑ j, ‖signCorrect b (PhysicalPolygonGauge.normalize z) j‖ = 1 := by
    cases b <;> simp [signCorrect, PhysicalPolygonGauge.normalize_perimeter]
  rw [read_centered hg hρ hgauge hunit, signCorrect_involutive, PhysicalPolygonGauge.inverse_normalize]

end QG.Scalar.Microscopic.PhysicalPolygonFrame
