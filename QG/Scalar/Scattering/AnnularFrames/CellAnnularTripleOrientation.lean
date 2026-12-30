import QG.Scalar.Scattering.AnnularFrames.CellAnnularTriplePatchMeasure
import QG.Scalar.Scattering.AnnularFrames.CellAnnularRestMeasureAction
import QG.Scalar.BlackHoles.Binding.Vacancies.VacancyFrameHaar

/-! The sorted proper-triad coordinate has Haar law on each rotationally
invariant framed part of the three-body rest carrier. -/

noncomputable section
open Filter MeasureTheory Set Function
open scoped ENNReal Topology InnerProductSpace Matrix Classical

namespace QG.Scalar.Scattering.AnnularFrame
open ScalarModel Boson QG.Scalar.Binding

open private rotationInv from QG.Scalar.BlackHoles.Binding.Vacancies.VacancyOrbit
open private vacancyFrameResidual vacancyFrameResidual_continuousAt vacancyFrameBasis
  from QG.Scalar.BlackHoles.Binding.Vacancies.VacancyRotationFrame
open private vacancySO3_univ from QG.Scalar.BlackHoles.Binding.Vacancies.VacancyFrameHaar
open private tripleFrameLegs tripleFrameLegs_continuousAt
  from QG.Scalar.Scattering.AnnularFrames.CellAnnularTripleFrame
open private restMomentum_measurePreserving
  from QG.Scalar.Scattering.AnnularFrames.CellAnnularRestMeasureAction

set_option maxHeartbeats 350000

private def spatialRotationLorentz (R : VacancyRotation) : Lorentz where
  L := (LinearEquiv.refl ℝ ℝ).prodCongr R.val.toLinearEquiv
  metric x y := by
    change -x.1 * y.1 + ⟪R.val x.2, R.val y.2⟫_ℝ =
      -x.1 * y.1 + ⟪x.2, y.2⟫_ℝ
    rw [R.val.inner_map_map]
  proper := by
    change (LinearMap.prodMap (LinearMap.id : ℝ →ₗ[ℝ] ℝ)
      R.val.toLinearEquiv.toLinearMap).det = 1
    rw [LinearMap.det_prodMap, LinearMap.det_id, R.property, one_mul]
  future := by change 0 < (1 : ℝ); norm_num

theorem occupationRestMeasure_rotation (R : VacancyRotation) (n : ℕ) :
    MeasurePreserving (fun q : Shell (2+n) => R.val ∘ q)
      (occupationRestMeasure n) (occupationRestMeasure n) := by
  let A := spatialRotationLorentz R
  have hA : A.L (1, 0) = (1, 0) := Prod.ext rfl (map_zero R.val)
  exact restMomentum_measurePreserving A hA n

private theorem isOpen_tripleDistinct :
    IsOpen {q : Shell 3 | Injective (fun i => ‖q i‖)} := by
  have h : {q : Shell 3 | Injective (fun i => ‖q i‖)} =
      ⋂ i : Fin 3, ⋂ j : Fin 3, ⋂ _ : i ≠ j, {q : Shell 3 | ‖q i‖ ≠ ‖q j‖} := by
    ext q
    simp only [mem_iInter, mem_ofPred_eq]
    exact ⟨fun h i j hne he => hne (h he), fun h i j he => by
      by_contra hne
      exact h i j hne he⟩
  rw [h]
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    isOpen_iInter_of_finite fun _ => (isClosed_eq (continuous_apply i).norm
      (continuous_apply j).norm).isOpen_compl

theorem isOpen_tripleFrameDomain : IsOpen tripleFrameDomain := by
  rw [isOpen_iff_mem_nhds]
  intro q hq
  have hd := isOpen_tripleDistinct.mem_nhds hq.1
  have hlegs := tripleFrameLegs_continuousAt hq.1
  have hfirst := hlegs.fst.eventually_ne hq.2.1
  have hres := (vacancyFrameResidual_continuousAt hq.2.1).comp hlegs
  have hsecond := hres.eventually_ne hq.2.2
  filter_upwards [hd, hfirst, hsecond] with p hp h₁ h₂
  exact ⟨hp, h₁, h₂⟩

/-- The proper-triad matrix on regular triples, extended by the identity on
the singular set. -/
def tripleFrameMatrix (q : Shell 3) : VacancySO3 :=
  if hq : q ∈ tripleFrameDomain then (tripleFrame ⟨q, hq⟩).matrix else 1

theorem measurable_tripleFrameMatrix : Measurable tripleFrameMatrix :=
  (VacancyProperFrame.matrix_measurable.comp tripleFrame_measurable).dite
    measurable_const isOpen_tripleFrameDomain.measurableSet

theorem tripleFrameMatrix_rotate_perm {q : Shell 3} (hq : q ∈ tripleFrameDomain)
    (R : VacancyRotation) (σ : Equiv.Perm (Fin 3)) :
    tripleFrameMatrix (R.val ∘ q ∘ σ) =
      vacancySpatialRotationMatrix R * tripleFrameMatrix q := by
  simp only [tripleFrameMatrix, dite_eq_left hq, dite_eq_left (tripleFrameDomain_rotate_perm hq R σ)]
  apply Subtype.ext
  let b := vacancyFrameBasis.toBasis
  let a := (tripleFrame ⟨q, hq⟩).val
  change b.toMatrix (tripleFrame ⟨R.val ∘ q ∘ σ, tripleFrameDomain_rotate_perm hq R σ⟩).val =
    (vacancySpatialRotationMatrix R).val * b.toMatrix a
  rw [tripleFrame_rotate_perm hq R σ]
  ext i j
  have h := congrFun (LinearMap.toMatrix_mulVec_repr b b R.val.toLinearEquiv.toLinearMap (a j)) i
  simpa only [Module.Basis.toMatrix_apply, LinearMap.toMatrix_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct,
    vacancySpatialRotationMatrix, VacancyProperFrame.matrix, Function.comp_apply,
    LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv, OrthonormalBasis.coe_toBasis, a, b]
    using h.symm

theorem tripleFrameMatrix_reverse {q : Shell 3} (hq : q ∈ tripleFrameDomain) :
    tripleFrameMatrix (-q) = tripleFrameMatrix q * vacancyFrameHalfTurn := by
  simp only [tripleFrameMatrix, dite_eq_left hq, dite_eq_left (tripleFrameDomain_neg hq)]
  apply Subtype.ext
  let b := vacancyFrameBasis.toBasis
  let a := (tripleFrame ⟨q, hq⟩).val
  change b.toMatrix (tripleFrame ⟨-q, tripleFrameDomain_neg hq⟩).val =
    b.toMatrix a * Matrix.diagonal ![-1, -1, 1]
  rw [tripleFrame_neg hq]
  ext i j
  rw [Matrix.mul_diagonal]
  fin_cases j <;> simp [Module.Basis.toMatrix, a]

/-- On a rotationally invariant measurable cut inside the nonsingular
triad domain, the orientation has Haar law with the cut's physical mass. -/
theorem tripleFrameMatrix_map_restrict {S : Set (Shell 3)} (hS : MeasurableSet S)
    (hdom : S ⊆ tripleFrameDomain)
    (hrot : ∀ R : VacancyRotation, ∀ q, R.val ∘ q ∈ S ↔ q ∈ S) :
    Measure.map tripleFrameMatrix ((occupationRestMeasure 1).restrict S) =
      occupationRestMeasure 1 S • vacancySO3Haar := by
  let μ := occupationRestMeasure 1
  let ν := μ.restrict S
  let M := Measure.map tripleFrameMatrix ν
  let _ : IsFiniteMeasure M := ν.isFiniteMeasure_map tripleFrameMatrix
  let _ : Measure.IsMulLeftInvariant M := by
    constructor
    intro g
    obtain ⟨R, rfl⟩ := vacancySpatialRotationMatrix_surjective g
    let e := (vacancyShellIsometry R.val 3).toHomeomorph.toMeasurableEquiv
    let Q := vacancySpatialRotationMatrix R
    have he : Measure.map e μ = μ := (occupationRestMeasure_rotation R 1).map_eq
    have hpre : e ⁻¹' S = S := Set.ext fun q => hrot R q
    have hare : Measure.map e ν = ν := by
      change Measure.map e (μ.restrict S) = μ.restrict S
      rw [← hpre, ← e.restrict_map, he, hpre]
    have hact : (Q * ·) ∘ tripleFrameMatrix =ᵐ[ν] tripleFrameMatrix ∘ e := by
      filter_upwards [ae_restrict_mem (μ := μ) hS] with q hq
      exact (tripleFrameMatrix_rotate_perm (hdom hq) R (Equiv.refl _)).symm
    change Measure.map (Q * ·) (Measure.map tripleFrameMatrix ν) = _
    rw [Measure.map_map (measurable_const_mul Q) measurable_tripleFrameMatrix,
      Measure.map_congr hact, ← Measure.map_map measurable_tripleFrameMatrix e.measurable,
      hare]
  have h := Measure.haarMeasure_unique M vacancySO3_univ
  have hM : M univ = μ S := by
    change Measure.map tripleFrameMatrix (μ.restrict S) univ = μ S
    rw [Measure.map_apply measurable_tripleFrameMatrix MeasurableSet.univ, preimage_univ,
      Measure.restrict_apply_univ]
  exact h.trans (congrArg (· • vacancySO3Haar) hM)

/-- The joint orientation and ordered lengths law factors as Haar times
the shape marginal on any rotationally invariant regular subset of the
physical rest carrier. On already sorted triples these are the sorted
lengths. -/
theorem tripleFrameMatrix_length_product {S : Set (Shell 3)} (hS : MeasurableSet S)
    (hdom : S ⊆ tripleFrameDomain)
    (hrot : ∀ R : VacancyRotation, ∀ q, R.val ∘ q ∈ S ↔ q ∈ S) :
    let μ := (occupationRestMeasure 1).restrict S
    let d : Shell 3 → Fin 3 → ℝ := fun q i => ‖q i‖
    Measure.map (fun q => (tripleFrameMatrix q, d q)) μ =
      vacancySO3Haar.prod (Measure.map d μ) := by
  intro μ d
  have hd : Measurable d := Measurable.of_eval fun i => (continuous_apply i).norm.measurable
  let _ : IsFiniteMeasure (Measure.map d μ) := μ.isFiniteMeasure_map d
  symm
  apply Measure.prod_eq
  intro A T hA hT
  let B := d ⁻¹' T
  have hB : MeasurableSet B := hd hT
  have hSB : MeasurableSet (S ∩ B) := hS.inter hB
  have hrotB (R : VacancyRotation) (q : Shell 3) : R.val ∘ q ∈ B ↔ q ∈ B := by
    have he : d (R.val ∘ q) = d q := funext fun i => R.val.norm_map (q i)
    change d (R.val ∘ q) ∈ T ↔ d q ∈ T
    rw [he]
  have hf := tripleFrameMatrix_map_restrict hSB (fun _ h => hdom h.1)
    fun R q => and_congr (hrot R q) (hrotB R q)
  have hA' : MeasurableSet (tripleFrameMatrix ⁻¹' A) := measurable_tripleFrameMatrix hA
  have hrect : (fun q => (tripleFrameMatrix q, d q)) ⁻¹' (A ×ˢ T) =
      (tripleFrameMatrix ⁻¹' A) ∩ B := rfl
  have heval := congrArg (fun ν : Measure VacancySO3 => ν A) hf
  rw [Measure.map_apply measurable_tripleFrameMatrix hA, Measure.restrict_apply hA',
    Measure.smul_apply, smul_eq_mul] at heval
  calc
    _ = occupationRestMeasure 1 ((tripleFrameMatrix ⁻¹' A) ∩ (S ∩ B)) := by
      rw [Measure.map_apply (measurable_tripleFrameMatrix.prodMk hd) (hA.prod hT), hrect]
      change ((occupationRestMeasure 1).restrict S) ((tripleFrameMatrix ⁻¹' A) ∩ B) = _
      rw [Measure.restrict_apply (hA'.inter hB)]
      exact congrArg (occupationRestMeasure 1) (by ext q; simp only [mem_inter_iff]; tauto)
    _ = occupationRestMeasure 1 (S ∩ B) * vacancySO3Haar A := heval
    _ = _ := by
      rw [Measure.map_apply hd hT]
      change _ = vacancySO3Haar A * ((occupationRestMeasure 1).restrict S) B
      rw [Measure.restrict_apply hB, inter_comm B S, mul_comm]

end QG.Scalar.Scattering.AnnularFrame
