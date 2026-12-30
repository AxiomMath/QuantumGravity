import QG.Scalar.BlackHoles.Binding.Vacancies.VacancyRotationFrame

/-! A Borel orthonormal frame in the plane normal to spatial momentum. -/

noncomputable section
open Set MeasureTheory
open scoped Classical InnerProductSpace Matrix

namespace QG.Scalar.Scattering
open ScalarModel
open private vacancyAxes vacancyAxes_proper vacancyFrameResidual vacancyFrameResidual_ne_zero_iff
  vacancyFrameCross vacancyFrameCross_continuous from QG.Scalar.BlackHoles.Binding.Vacancies.VacancyRotationFrame

private def axialFrameSeed (P : Space3) : Space3 :=
  if P 0 = 0 then axis 0 else axis 1

private theorem measurable_axialFrameSeed : Measurable axialFrameSeed :=
  measurable_const.ite (measurableSet_eq_fun (PiLp.continuous_apply 2 _ 0).measurable measurable_const)
    measurable_const

private theorem axialFrameSeed_residual {P : Space3} (hP : P ≠ 0) :
    vacancyFrameResidual P (axialFrameSeed P) ≠ 0 := by
  rw [vacancyFrameResidual_ne_zero_iff hP, LinearIndependent.pair_iff' hP]
  intro r hr
  have h := congrArg (fun x : Space3 => x 0) hr
  by_cases h0 : P 0 = 0
  · simp [axialFrameSeed, h0, axis, PiLp.smul_apply] at h
  · have h' : r * P 0 = 0 := by
      simpa [axialFrameSeed, h0, axis, PiLp.smul_apply, PiLp.single_apply] using h
    have hr0 := (mul_eq_zero.mp h').resolve_right h0
    have h1 := congrArg (fun x : Space3 => x 1) hr
    simp [axialFrameSeed, h0, hr0, axis] at h1

private def reserveMomentumAxes (P : Space3) : Fin 3 → Space3 := vacancyAxes P (axialFrameSeed P)

/-- First axis in the transverse real plane. -/
def reservePlaneE (P : Space3) : Space3 := reserveMomentumAxes P 1

/-- Second axis, oriented by the normalized spatial momentum. -/
def reservePlaneF (P : Space3) : Space3 := reserveMomentumAxes P 2

private theorem measurable_axialNormalize : Measurable (NormedSpace.normalize : Space3 → Space3) :=
  (continuous_norm.measurable.inv).smul measurable_id

theorem measurable_reservePlaneE : Measurable reservePlaneE := by
  unfold reservePlaneE reserveMomentumAxes vacancyAxes vacancyFrameResidual
  change Measurable (fun P => NormedSpace.normalize
    (axialFrameSeed P - ⟪NormedSpace.normalize P, axialFrameSeed P⟫_ℝ • NormedSpace.normalize P))
  have hi : Measurable (fun P => ⟪NormedSpace.normalize P, axialFrameSeed P⟫_ℝ) :=
    measurable_axialNormalize.inner measurable_axialFrameSeed
  exact measurable_axialNormalize.comp (measurable_axialFrameSeed.sub (hi.smul measurable_axialNormalize))

theorem measurable_reservePlaneF : Measurable reservePlaneF := by
  change Measurable (fun P => vacancyFrameCross (NormedSpace.normalize P) (reservePlaneE P))
  exact vacancyFrameCross_continuous.measurable.comp (measurable_axialNormalize.prodMk measurable_reservePlaneE)

/-- The selected axes are orthonormal and span the transverse plane at every
nonzero physical spatial momentum. -/
theorem reservePlaneFrame_spec {P : Space3} (hP : P ≠ 0) :
    ‖reservePlaneE P‖ = 1 ∧ ‖reservePlaneF P‖ = 1 ∧ ⟪reservePlaneE P,reservePlaneF P⟫_ℝ = 0 ∧
      (ℝ ∙ reservePlaneE P) ⊔ (ℝ ∙ reservePlaneF P) = (ℝ ∙ P)ᗮ := by
  let a := reserveMomentumAxes P
  let K := (ℝ ∙ P)ᗮ
  have hA : Orthonormal ℝ a := (vacancyAxes_proper hP (axialFrameSeed_residual hP)).1
  have hP0 : P = ‖P‖ • a 0 := (NormedSpace.norm_smul_normalize P).symm
  have heK : a 1 ∈ K := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, hP0, real_inner_smul_left, hA.2 (by decide : (0 : Fin 3) ≠ 1), mul_zero]
  have hfK : a 2 ∈ K := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, hP0, real_inner_smul_left, hA.2 (by decide : (0 : Fin 3) ≠ 2), mul_zero]
  refine ⟨hA.1 _, hA.1 _, hA.2 (by decide : (1 : Fin 3) ≠ 2), ?_⟩
  change (ℝ ∙ a 1) ⊔ (ℝ ∙ a 2) = K
  have hK : Module.finrank ℝ K = 2 := by
    have hd := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ P)
    rw [finrank_span_singleton hP] at hd
    have he : Module.finrank ℝ Space3 = 3 := by simp [Space3]
    change 1 + Module.finrank ℝ K = _ at hd
    omega
  have hpair : Orthonormal ℝ ![a 1,a 2] := by
    convert hA.comp (fun i : Fin 2 => i.succ) (Fin.succ_injective 2) using 1
    funext i
    fin_cases i <;> rfl
  have hrange : Set.range ![a 1,a 2] = {a 1,a 2} := by
    ext q
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i <;> simp
    · simp only [mem_insert_iff, mem_singleton_iff]
      rintro (rfl | rfl)
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
  have hd := finrank_span_eq_card hpair.linearIndependent
  rw [hrange, Set.insert_eq, Submodule.span_union, Fintype.card_fin] at hd
  apply Submodule.eq_of_le_of_finrank_le
    (sup_le ((Submodule.span_singleton_le_iff_mem ..).mpr heK)
      ((Submodule.span_singleton_le_iff_mem ..).mpr hfK))
  rw [hK, hd]

/-- The first axis is even under momentum reversal. -/
theorem reservePlaneE_neg (P : Space3) : reservePlaneE (-P) = reservePlaneE P := by
  have hseed : axialFrameSeed (-P) = axialFrameSeed P := by simp [axialFrameSeed, PiLp.neg_apply]
  have hnormalize : NormedSpace.normalize (-P) = -NormedSpace.normalize P := by
    simp [NormedSpace.normalize, norm_neg, smul_neg]
  change NormedSpace.normalize (vacancyFrameResidual (-P) (axialFrameSeed (-P))) =
    NormedSpace.normalize (vacancyFrameResidual P (axialFrameSeed P))
  rw [hseed]
  unfold vacancyFrameResidual
  simp only [hnormalize, inner_neg_left, neg_smul, smul_neg, neg_neg]

/-- The oriented second axis is odd under momentum reversal. -/
theorem reservePlaneF_neg (P : Space3) : reservePlaneF (-P) = -reservePlaneF P := by
  change vacancyFrameCross (NormedSpace.normalize (-P)) (reservePlaneE (-P)) =
    -vacancyFrameCross (NormedSpace.normalize P) (reservePlaneE P)
  rw [reservePlaneE_neg]
  simp [vacancyFrameCross, NormedSpace.normalize, norm_neg, smul_neg]

end QG.Scalar.Scattering
