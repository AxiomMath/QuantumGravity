import QG.Scalar.Scattering.Collision.Angular.SubleadingMollifier
import QG.Scalar.Scattering.Collision.Angular.SubleadingWeakKernel
import QG.Scalar.Scattering.Collision.Angular.AngularOperator

/-! A single even transfer function for the residual scalar form.
Reflection in the incident direction is harmless on all symmetric tests. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel QG.Scalar.Binding

open private SubleadingMollifier.antipode SubleadingMollifier.angleOf_neg_eq_antipode
  SubleadingMollifier.transfer_antipode SubleadingMollifier.transfer_comm
  from QG.Scalar.Scattering.Collision.Angular.SubleadingMollifierCap
open private BoundedFibreKernel.integrable_row BoundedFibreKernel.act_aestronglyMeasurable
  from QG.Scalar.Scattering.Collision.Angular.AngularOperator

private local instance : CompactSpace Angle := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
private local instance : IsFiniteMeasure phaseTwo := ⟨by rw [phaseTwo_univ_eq]; exact ENNReal.ofReal_lt_top⟩
local notation "Test" => C(Angle, ℂ)
local notation "Form" => Test →L⋆[ℂ] Test →L[ℂ] ℂ

def subleadingPairing (K : Angle → Angle → ℂ) (u v : Angle → ℂ) : ℂ :=
  ∫ b, ∫ a, conj (v b) * K b a * u a ∂phaseTwo ∂phaseTwo

private theorem continuous_integrable {u : Angle → ℂ} (hu : Continuous u) :
    Integrable u phaseTwo := hu.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem row_test_integrable (K : BoundedFibreKernel Angle) {u v : Angle → ℂ}
    (hu : Continuous u) (hv : Continuous v) :
    Integrable (fun b => conj (v b) * K.act phaseTwo u b) phaseTwo := by
  have h := continuous_integrable hu
  apply ((continuous_integrable hv).norm.mul_const (K.bound * ∫ a, ‖u a‖ ∂phaseTwo)).mono'
    ((Complex.continuous_conj.comp hv).aestronglyMeasurable.mul
      (BoundedFibreKernel.act_aestronglyMeasurable phaseTwo K h.aestronglyMeasurable))
  filter_upwards with b
  change ‖conj (v b) * K.act phaseTwo u b‖ ≤ _
  rw [norm_mul, RCLike.norm_conj]
  exact mul_le_mul_of_nonneg_left (K.norm_act_le phaseTwo h b) (norm_nonneg _)

theorem subleadingPairing_add (K J : BoundedFibreKernel Angle) {u v : Angle → ℂ}
    (hu : Continuous u) (hv : Continuous v) :
    subleadingPairing (fun b a => K.value b a + J.value b a) u v =
      subleadingPairing K.value u v + subleadingPairing J.value u v := by
  have he (b : Angle) :
      (∫ a, (K.value b a + J.value b a) * u a ∂phaseTwo) =
        K.act phaseTwo u b + J.act phaseTwo u b := by
    simp_rw [add_mul]
    exact integral_add (BoundedFibreKernel.integrable_row phaseTwo K (continuous_integrable hu) b)
      (BoundedFibreKernel.integrable_row phaseTwo J (continuous_integrable hu) b)
  simp only [subleadingPairing, mul_assoc, integral_const_mul, he]
  simp only [mul_add]
  exact integral_add (row_test_integrable K hu hv) (row_test_integrable J hu hv)

theorem subleadingPairing_smul (z : ℂ) (K : Angle → Angle → ℂ) (u v : Angle → ℂ) :
    subleadingPairing (fun b a => z * K b a) u v = z * subleadingPairing K u v := by
  simp only [subleadingPairing,mul_left_comm (conj _) z, mul_assoc, integral_const_mul]

private theorem reflect_integral {F : ℝ → ℂ} (hm : Measurable F)
    {C : ℝ} (hb : ∀ r, ‖F r‖ ≤ C)
    {u : Angle → ℂ} (hu : symmetricAngle u) (b : Angle) :
    (∫ a, (F (subleadingAngle b a) + F (1-subleadingAngle b a)) / 2 * u a ∂phaseTwo) =
      ∫ a, F (subleadingAngle b a) * u a ∂phaseTwo := by
  let ρ := angleIsometry (LinearIsometryEquiv.neg ℝ)
  let f (a : Angle) := F (subleadingAngle b a) * u a
  have hρ : MeasurePreserving ρ phaseTwo phaseTwo := angleIsometry_measurePreserving _
  have hf : Measurable f :=
    (hm.comp (by unfold subleadingAngle; fun_prop : Measurable (subleadingAngle b))).mul hu.1.measurable
  have hi : Integrable f phaseTwo := by
    refine ((continuous_integrable hu.1).norm.const_mul C).mono' hf.aestronglyMeasurable ?_
    filter_upwards with a
    dsimp only [f]
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hb _) (norm_nonneg _)
  have h : (∫ a, f (ρ a) ∂phaseTwo) = ∫ a, f a ∂phaseTwo := by
    have h' := integral_map (μ := phaseTwo) hρ.measurable.aemeasurable hf.aestronglyMeasurable
    rw [hρ.map_eq] at h'
    exact h'.symm
  have he (a : Angle) : (F (subleadingAngle b a) + F (1-subleadingAngle b a)) / 2 * u a =
      (f a + f (ρ a))/2 := by
    have hu' := hu.2 a
    rw [SubleadingMollifier.angleOf_neg_eq_antipode] at hu'
    change (F (subleadingAngle b a) + F (1-subleadingAngle b a)) / 2 * u a =
      (f a + F (subleadingAngle b (SubleadingMollifier.antipode a)) *
        u (SubleadingMollifier.antipode a))/2
    rw [hu', SubleadingMollifier.transfer_comm b (SubleadingMollifier.antipode a),
      SubleadingMollifier.transfer_antipode, SubleadingMollifier.transfer_comm a b]
    dsimp only [f]
    ring
  simp_rw [he]
  have hiρ : Integrable (fun a => f (ρ a)) phaseTwo := hρ.integrable_comp_of_integrable hi
  rw [integral_div, integral_add hi hiρ, h]
  change ((∫ a, f a ∂phaseTwo) + ∫ a, f a ∂phaseTwo)/2 = ∫ a, f a ∂phaseTwo
  ring

/-- The same pointwise price works on all transfer parameters, including the
two endpoints, and a single representative works for all angular packets. -/
theorem exists_subleadingRepresentation (B : Form) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ u v : Test, symmetricAngle u → symmetricAngle v →
      ‖B v u‖ ≤ C * (∫ b, ‖v b‖ ∂phaseTwo) * (∫ a, ‖u a‖ ∂phaseTwo))
    (hrot : ∀ (R : VacancyRotation) (u v : Test), symmetricAngle u → symmetricAngle v →
      B (v.comp (subleadingAngleRotation R)) (u.comp (subleadingAngleRotation R)) = B v u) :
    ∃ F : ℝ → ℂ, Measurable F ∧ (∀ r, ‖F r‖ ≤ C) ∧ (∀ r, F r = F (1-r)) ∧
      ∀ u v : Test, symmetricAngle u → symmetricAngle v →
        subleadingPairing (fun b a => F (subleadingAngle b a)) u v = B v u := by
  obtain ⟨g,hm,hb,h⟩ := exists_subleadingMollifier B hC hbound hrot
  obtain ⟨F,hF,hFB,hlim⟩ := subleading_weak_kernel hC g hm hb
  refine ⟨fun r => (F r + F (1-r))/2, by fun_prop, fun r => ?_, fun r => ?_, ?_⟩
  · rw [norm_div, Complex.norm_ofNat]
    exact (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
      ((norm_add_le _ _).trans ((add_le_add (hFB r) (hFB _)).trans_eq (by ring)))
  · simp only [sub_sub_cancel,add_comm]
  intro u v hu hv
  rw [← hlim u v hu.1 hv.1 _ (h u v hu hv)]
  simp only [subleadingPairing, mul_assoc, integral_const_mul, reflect_integral hF hFB hu]

end QG.Scalar.Scattering
