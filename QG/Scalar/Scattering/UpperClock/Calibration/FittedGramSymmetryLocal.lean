import QG.Scalar.Scattering.UpperClock.TrialRows.FittedCartesianSymmetry
import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialStageGram
import QG.Scalar.Geometry.Normalization.Blocks

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.Recognition QG.Canonical
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Scattering
namespace FittedGramSymmetry

open QG.Boson QG.Boson.TensorTests QG.Scalar.Binding
open BindingSourceRotation (spinEntry spinWeight)
open BindingInternalRotation (spatial)
open private rotation_screenCoordinate rest_transport_component spatialPart spatialEntry screenCoordinate_conj_neg
  from QG.Scalar.Geometry.Normalization.Blocks
open private spatial_inv spinEntry_inv from QG.Scalar.BlackHoles.Binding.Vacancies.BindingInternalRotation

def Radial (f : Space3 → ℝ) : Prop :=
  ∀ (Q : Space3 ≃ₗᵢ[ℝ] Space3) k, f (Q k) = f k

theorem radial_neg {g : Space3 → ℝ} (hg : Radial g) (k : Space3) : g (-k) = g k :=
  hg (LinearIsometryEquiv.neg ℝ) k

theorem trialWindowKernel_rotation {g : Space3 → ℝ} (hg : Radial g)
    (Q : Space3 ≃ₗᵢ[ℝ] Space3) (p k : Space3) :
    trialWindowKernel g 0 (Q p) (Q k) = trialWindowKernel g 0 p k := by
  unfold trialWindowKernel
  rw [← Q.measurePreserving.integral_comp Q.toMeasurableEquiv.measurableEmbedding]
  simp only [sub_zero, hg Q, ← map_sub, Q.inner_map_map]

private theorem trialWindowKernel_mate (g : Space3 → ℝ) (p k : Space3) :
    trialWindowKernel g 0 (-p) (-k) = conj (trialWindowKernel g 0 p k) := by
  simp only [trialWindowKernel, map_mul, map_pow, Complex.conj_ofReal, ← integral_conj]
  congr 1
  apply integral_congr_ae
  refine Eventually.of_forall fun y => ?_
  have hc (a : ℝ) : conj (cis a) = cis (-a) := by
    simp only [cis, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_neg, neg_mul, mul_neg]
  simp only [hc, neg_sub_neg, ← neg_sub k p, inner_neg_right]

private theorem componentEntry_rotation (g : VacancySO3) (a b : Component) :
    (QG.Scalar.Geometry.componentEntry (physicalRotationLorentz g) a b : ℂ) =
      spinEntry (spatial g) a b := by
  rcases a with ⟨i,j⟩ | ⟨⟩ <;> rcases b with ⟨r,s⟩ | ⟨⟩ <;>
    simp [QG.Scalar.Geometry.componentEntry, spinEntry, spatialEntry, spatialPart, physicalRotationLorentz]

private theorem componentEntry_rotation_inv (g : VacancySO3) (a b : Component) :
    (QG.Scalar.Geometry.componentEntry (inverseBoost (physicalRotationLorentz g)) a b : ℂ) =
      spinEntry (spatial g) b a := by
  have h (p : Space3) : spatialPart (inverseBoost (physicalRotationLorentz g)) p = (spatial g).symm p := rfl
  have h' (a b : Component) :
      (QG.Scalar.Geometry.componentEntry (inverseBoost (physicalRotationLorentz g)) a b : ℂ) =
        spinEntry (spatial g⁻¹) a b := by
    rw [spatial_inv]
    rcases a with ⟨i,j⟩ | ⟨⟩ <;> rcases b with ⟨r,s⟩ | ⟨⟩ <;>
      simp [QG.Scalar.Geometry.componentEntry, spinEntry, spatialEntry, h]
  rw [h', spinEntry_inv]
  rcases a with ⟨i,j⟩ | ⟨⟩ <;> rcases b with ⟨r,s⟩ | ⟨⟩ <;> simp [spinEntry]

theorem screenCoordinate_rotation (g : VacancySO3) (p : Space3) (a e : Component) :
    (∑ b, screenCoordinate b (spatial g p) a * spinEntry (spatial g) b e) =
      ∑ d, spinEntry (spatial g) a d * screenCoordinate e p d := by
  let A := physicalRotationLorentz g
  by_cases hp : p = 0
  · subst p
    rcases a with ⟨i,j⟩ | ⟨⟩ <;> rcases e with ⟨r,s⟩ | ⟨⟩ <;>
      simp [map_zero, spinEntry, screenCoordinate, Fintype.sum_sum_type]
  have h := congrFun (rotation_screenCoordinate A (physicalRotationLorentz_rest g) hp e) a
  rw [rest_transport_component A (physicalRotationLorentz_rest g) (screenCoordinate_screen _ _) a] at h
  have hm : momentumMap A p = spatial g p := rfl
  rw [hm] at h
  simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, A, componentEntry_rotation_inv,
    componentEntry_rotation, mul_comm] using h.symm

private theorem screenCoordinate_mate (a b : Component) (p : Space3) :
    screenCoordinate a (-p) b = conj (screenCoordinate a p b) := by
  rw [← screenCoordinate_conj_neg a b p, starRingEnd_self_apply]

private theorem screenCoordinate_pair_projection (p : Space3) (a b : Component) :
    (∑ d, conj (screenCoordinate a p d) * screenCoordinate b p d) = screenCoordinate b p a := by
  by_cases hp : p = 0
  · subst p
    rcases a with ⟨i,j⟩ | ⟨⟩ <;> rcases b with ⟨r,s⟩ | ⟨⟩ <;>
      simp [screenCoordinate, Fintype.sum_sum_type]
  exact screenCoordinate_pair hp (screenCoordinate_screen b p) a

theorem localizedColumn_mate {g θ θ' : Space3 → ℝ} (hθ : Radial θ) (hθ' : Radial θ')
    (a d : Component) (p k : Space3) :
    trialLocalizedColumn g θ θ' a d (-p) (-k) = conj (trialLocalizedColumn g θ θ' a d p k) := by
  simp only [trialLocalizedColumn, trialWindowKernel_mate, radial_neg hθ, radial_neg hθ',
    screenCoordinate_mate, map_mul, Complex.conj_ofReal]

section Gram

variable {g θ θ' w : Space3 → ℝ}
variable (hg : Measurable g) (hmθ : Measurable θ) (hmθ' : Measurable θ') (hmw : Measurable w)
variable (hθ : ∀ k, θ k ∈ Icc 0 1) (hθ' : ∀ p, θ' p ∈ Icc 0 1)
variable (hS : HasCompactSupport θ') {W : ℝ} (hW : ∀ k, |w k| ≤ W)

private def gramScalar (g θ θ' w : Space3 → ℝ) (k l p : Space3) : ℂ :=
  conj ((θ' p : ℂ) * (trialWindowKernel g 0 p k * (θ k : ℂ))) *
    ((w p : ℂ) * (θ' p : ℂ) * (trialWindowKernel g 0 p l * (θ l : ℂ)))

private theorem gramScalar_rotation (hg : Radial g) (hθ : Radial θ) (hθ' : Radial θ')
    (hw : Radial w) (Q : Space3 ≃ₗᵢ[ℝ] Space3) (k l p : Space3) :
    gramScalar g θ θ' w (Q k) (Q l) (Q p) = gramScalar g θ θ' w k l p := by
  simp only [gramScalar, hθ Q, hθ' Q, hw Q, trialWindowKernel_rotation hg Q]

include hg hmθ hmθ' hmw hθ hθ' hS hW in
private theorem gramProjection (k l : Space3) (d e : Component) :
    Integrable (fun p => gramScalar g θ θ' w k l p * screenCoordinate e p d) ∧
      trialLocalizedWeightedGram g θ θ' w k l d e =
        ∫ p, gramScalar g θ θ' w k l p * screenCoordinate e p d := by
  let A (a : Component) (p : Space3) :=
    conj (trialLocalizedColumn g θ θ' a d p k) * ((w p : ℂ) * trialLocalizedColumn g θ θ' a e p l)
  have hI (a : Component) : Integrable (A a) := by
    let X := fun p => trialLocalizedColumn g θ θ' a d p k
    let Y := fun p => trialLocalizedColumn g θ θ' a e p l
    have hX : MemLp X 2 volume := trialLocalizedColumn_memLp hg hmθ hmθ' hθ hθ' hS d a k
    have hY : MemLp Y 2 volume := trialLocalizedColumn_memLp hg hmθ hmθ' hθ hθ' hS e a l
    have hB := (hX.norm.integrable_mul hY.norm).const_mul W
    have hM : AEStronglyMeasurable (A a) :=
      (Complex.continuous_conj.comp_aestronglyMeasurable hX.aestronglyMeasurable).mul
        (((Complex.continuous_ofReal.measurable.comp hmw).aestronglyMeasurable).mul hY.aestronglyMeasurable)
    refine hB.mono hM (Eventually.of_forall fun p => ?_)
    have hW₀ : 0 ≤ W := (abs_nonneg _).trans (hW p)
    change ‖conj (X p) * ((w p : ℂ) * Y p)‖ ≤ ‖W * (‖X p‖ * ‖Y p‖)‖
    simp only [norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hW₀, abs_norm]
    calc
      ‖X p‖ * (|w p| * ‖Y p‖) ≤ ‖X p‖ * (W * ‖Y p‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hW p) (norm_nonneg _)) (norm_nonneg _)
      _ = _ := by ring
  have hEq (p : Space3) : (∑ a, A a p) = gramScalar g θ θ' w k l p * screenCoordinate e p d := by
    rw [← screenCoordinate_pair_projection p d e, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [A, trialLocalizedColumn, gramScalar, map_mul]
    ring
  refine ⟨(integrable_finsetSum _ fun a _ => hI a).congr (Eventually.of_forall hEq), ?_⟩
  change ∑ a, ∫ p, A a p = _
  rw [← integral_finsetSum _ (fun a _ => hI a)]
  exact integral_congr_ae (Eventually.of_forall hEq)

include hg hmθ hmθ' hmw hθ hθ' hS hW in
theorem trialLocalizedWeightedGram_rotation (hgQ : Radial g) (hθQ : Radial θ) (hθ'Q : Radial θ')
    (hwQ : Radial w) (g0 : VacancySO3) (k l : Space3) (a e : Component) :
    (∑ b, trialLocalizedWeightedGram g θ θ' w (spatial g0 k) (spatial g0 l) a b *
      spinEntry (spatial g0) b e) =
      ∑ b, spinEntry (spatial g0) a b * trialLocalizedWeightedGram g θ θ' w k l b e := by
  let Q := spatial g0
  let C₀ (p : Space3) := gramScalar g θ θ' w k l p
  have hA (b : Component) :
      trialLocalizedWeightedGram g θ θ' w (Q k) (Q l) a b =
        ∫ p, C₀ p * screenCoordinate b (Q p) a := by
    rw [(gramProjection hg hmθ hmθ' hmw hθ hθ' hS hW (Q k) (Q l) a b).2,
      ← Q.measurePreserving.integral_comp Q.toMeasurableEquiv.measurableEmbedding]
    exact integral_congr_ae (Eventually.of_forall fun p => by
      dsimp only [C₀]
      rw [gramScalar_rotation hgQ hθQ hθ'Q hwQ Q])
  have hB (b : Component) :
      trialLocalizedWeightedGram g θ θ' w k l b e = ∫ p, C₀ p * screenCoordinate e p b :=
    (gramProjection hg hmθ hmθ' hmw hθ hθ' hS hW k l b e).2
  have hA₁ (b : Component) : Integrable (fun p => C₀ p * screenCoordinate b (Q p) a) := by
    refine (Q.measurePreserving.integrable_comp_of_integrable
      (gramProjection hg hmθ hmθ' hmw hθ hθ' hS hW (Q k) (Q l) a b).1).congr ?_
    exact Eventually.of_forall fun p => by
      change gramScalar g θ θ' w (Q k) (Q l) (Q p) * screenCoordinate b (Q p) a =
        C₀ p * screenCoordinate b (Q p) a
      rw [gramScalar_rotation hgQ hθQ hθ'Q hwQ Q]
  have hB₁ (b : Component) : Integrable (fun p => C₀ p * screenCoordinate e p b) :=
    (gramProjection hg hmθ hmθ' hmw hθ hθ' hS hW k l b e).1
  change (∑ b, trialLocalizedWeightedGram g θ θ' w (Q k) (Q l) a b * spinEntry Q b e) =
    ∑ b, spinEntry Q a b * trialLocalizedWeightedGram g θ θ' w k l b e
  simp_rw [hA, hB, ← integral_mul_const, ← integral_const_mul]
  rw [← integral_finsetSum _ (fun b _ => (hA₁ b).mul_const _),
    ← integral_finsetSum _ (fun b _ => (hB₁ b).const_mul _)]
  apply integral_congr_ae
  refine Eventually.of_forall fun p => ?_
  exact (by
    simpa only [Finset.mul_sum, mul_assoc, mul_left_comm, mul_comm] using
      congrArg (C₀ p * ·) (screenCoordinate_rotation g0 p a e))

end Gram

theorem trialLocalizedWeightedGram_mate {g θ θ' w : Space3 → ℝ}
    (hθ : Radial θ) (hθ' : Radial θ') (hw : Radial w) (k l : Space3) (d e : Component) :
    trialLocalizedWeightedGram g θ θ' w (-k) (-l) d e =
      conj (trialLocalizedWeightedGram g θ θ' w k l d e) := by
  simp only [trialLocalizedWeightedGram, map_sum]
  apply Finset.sum_congr rfl
  intro a _
  let N := LinearIsometryEquiv.neg ℝ (E := Space3)
  rw [← integral_conj, ← N.measurePreserving.integral_comp N.toMeasurableEquiv.measurableEmbedding]
  apply integral_congr_ae
  refine Eventually.of_forall fun p => ?_
  change conj (trialLocalizedColumn g θ θ' a d (-p) (-k)) *
    ((w (-p) : ℂ) * trialLocalizedColumn g θ θ' a e (-p) (-l)) = _
  simp only [localizedColumn_mate hθ hθ', radial_neg hw, map_mul, Complex.conj_ofReal]

def scalarSign (a : Component) : ℂ := if a = sc then -1 else 1

theorem trialLocalizedWeightedGram_sign (g θ θ' w : Space3 → ℝ) (k l : Space3) (a b : Component) :
    trialLocalizedWeightedGram g θ θ' w k l a b * scalarSign b =
      scalarSign a * trialLocalizedWeightedGram g θ θ' w k l a b := by
  by_cases h : (a = sc) ↔ (b = sc)
  · have hh : scalarSign a = scalarSign b := by unfold scalarSign; congr 1; exact propext h
    rw [hh, mul_comm]
  · have hz : trialLocalizedWeightedGram g θ θ' w k l a b = 0 := by
      unfold trialLocalizedWeightedGram
      refine Finset.sum_eq_zero fun d _ => ?_
      have hd (p : Space3) : conj (trialLocalizedColumn g θ θ' d a p k) *
          ((w p : ℂ) * trialLocalizedColumn g θ θ' d b p l) = 0 := by
        rcases a with ⟨i,j⟩ | ⟨⟩ <;> rcases b with ⟨r,s⟩ | ⟨⟩ <;>
          rcases d with ⟨u,v⟩ | ⟨⟩ <;> simp_all [trialLocalizedColumn, screenCoordinate, sc]
      simp only [hd, integral_zero]
    rw [hz, zero_mul, mul_zero]

end FittedGramSymmetry
end QG.Scalar.Scattering
