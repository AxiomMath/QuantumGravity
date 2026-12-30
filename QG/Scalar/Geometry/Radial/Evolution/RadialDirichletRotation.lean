import QG.Scalar.Geometry.MassVariation.MassRayDirichletEvaluation
import QG.Geometry.Constraints.SobPullback
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! Physical orthogonal pullback on the homogeneous ordered-jet completion. -/

noncomputable section

open MeasureTheory Filter Set
open scoped Topology BoundedContinuousFunction InnerProductSpace

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.Geometry QG.Approximation
open private linearPullbackTest testD_linearPullback from QG.Geometry.Constraints.SobPullback
open private scalarGradient_apply_slot from QG.Scalar.Geometry.Dirichlet.StrongSlot

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1000000

private abbrev Rotation := Space3 ≃ₗᵢ[ℝ] Space3

private abbrev rotationTest (U : Rotation) : Test →L[ℝ] Test :=
  linearPullbackTest U.symm.toContinuousLinearEquiv

private def rotationL2 (U : Rotation) : RealL2 →L[ℝ] RealL2 :=
  (Lp.compMeasurePreservingₗᵢ ℝ U.symm U.symm.measurePreserving).toContinuousLinearMap

private theorem rotationL2_norm (U : Rotation) (f : RealL2) :
    ‖rotationL2 U f‖ = ‖f‖ :=
  (Lp.compMeasurePreservingₗᵢ ℝ U.symm U.symm.measurePreserving).norm_map f

private theorem rotationL2_test (U : Rotation) (f : Test) :
    rotationL2 U (scalarL2 f) = scalarL2 (rotationTest U f) := by
  apply Lp.ext
  change ⇑(Lp.compMeasurePreserving U.symm U.symm.measurePreserving (scalarL2 f)) =ᵐ[volume]
    ⇑(scalarL2 (rotationTest U f))
  filter_upwards [
    Lp.coeFn_compMeasurePreserving (scalarL2 f) U.symm.measurePreserving,
    U.symm.measurePreserving.quasiMeasurePreserving.ae (f.coeFn_toLp 2 volume),
    (rotationTest U f).coeFn_toLp 2 volume] with x hx hfx hR
  rw [hx]
  exact hfx.trans hR.symm

private def rotationJetCoefficient (U : Rotation) {n : ℕ} (a b : Fin n → Axis) : ℝ :=
  ∏ k, (U.symm (axis (a k))) (b k)

private theorem rotation_axis_entry_bound (U : Rotation) (i j : Axis) :
    ‖(U (axis i)) j‖ ≤ 1 := by
  calc
    _ ≤ ‖U (axis i)‖ := PiLp.norm_apply_le (U (axis i)) j
    _ = 1 := by simp [axis, PiLp.norm_single]

private theorem rotationJetCoefficient_bound (U : Rotation) {n : ℕ} (a b : Fin n → Axis) :
    ‖rotationJetCoefficient U a b‖ ≤ 1 := by
  rw [rotationJetCoefficient, norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
    (fun i _ => rotation_axis_entry_bound U.symm (a i) (b i))

private theorem testDerivatives_rotation (U : Rotation) {n : ℕ} (a : Fin n → Axis) (f : Test) :
    testDerivatives (List.ofFn a) (rotationTest U f) =
      ∑ b : Fin n → Axis, rotationJetCoefficient U a b • rotationTest U
        (testDerivatives (List.ofFn b) f) := by
  induction n with
  | zero =>
    simp [testDerivatives, rotationJetCoefficient]
  | succ n ih =>
    rw [List.ofFn_succ, testDerivatives, ContinuousLinearMap.comp_apply, ih]
    rw [map_sum]
    simp_rw [map_smul, testD_linearPullback, Finset.smul_sum, smul_smul]
    rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => Axis)).sum_comp]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [rotationJetCoefficient, Fin.prod_univ_succ, Fin.consEquiv_apply, Fin.cons_zero,
      Fin.cons_succ, List.ofFn_succ, testDerivatives, ContinuousLinearMap.comp_apply]
    rw [mul_comm]
    rfl

private def rotateJetComponent (U : Rotation) {s : ℕ} (a : Orders s) (i j : Axis) :
    Jets s →L[ℝ] RealL2 :=
  ∑ b : Fin a.1.val → Axis, ∑ l : Axis,
    (rotationJetCoefficient U a.2 b * (U.symm (axis i)) l) •
     rotationL2 U ∘L ((PiLp.proj 2 (fun _ : Axis × Axis => RealL2) (𝕜 := ℝ) (l,j)) ∘L
       PiLp.proj 2 (fun _ : Orders s => TensorL2) (𝕜 := ℝ) ⟨a.1,b⟩)

private def rotateJet (U : Rotation) (s : ℕ) : Jets s →L[ℝ] Jets s :=
  (PiLp.continuousLinearEquiv 2 ℝ _).symm.toContinuousLinearMap ∘L
    (ContinuousLinearMap.pi fun a =>
      (PiLp.continuousLinearEquiv 2 ℝ _).symm.toContinuousLinearMap ∘L
        ContinuousLinearMap.pi fun (ij : Axis × Axis) => rotateJetComponent U a ij.1 ij.2)

private theorem rotateJet_apply (U : Rotation) {s : ℕ} (v : Jets s) (a : Orders s) (i j : Axis) :
    rotateJet U s v a (i,j) =
      ∑ b : Fin a.1.val → Axis, ∑ l : Axis,
        (rotationJetCoefficient U a.2 b * (U.symm (axis i)) l) •
          rotationL2 U (v ⟨a.1,b⟩ (l,j)) := by
  simp [rotateJet, rotateJetComponent]

private theorem rotateJet_test (U : Rotation) (s : ℕ) (f : Test) :
    rotateJet U s (scalarJets s f) = scalarJets s (rotationTest U f) := by
  apply PiLp.ext
  intro a
  apply PiLp.ext
  rintro ⟨i,j⟩
  rw [rotateJet_apply]
  simp only [scalarJets_apply, scalarGradient_apply_slot]
  by_cases h : j = 0
  · simp only [ite_eq_left h]
    rw [testDerivatives_rotation, map_sum, map_sum]
    simp_rw [map_smul, testD_linearPullback, map_sum, map_smul, Finset.smul_sum, smul_smul]
    simp only [rotationL2_test]
    rfl
  · simp [h]

private theorem rotateJet_mem (U : Rotation) (s : ℕ) (u : ScalarCompletion s) :
    rotateJet U s u.val ∈ scalarSpace s := by
  refine (dense_scalar s).induction_on u
    ((Submodule.isClosed_topologicalClosure _).preimage
      ((rotateJet U s).continuous.comp continuous_subtype_val)) ?_
  intro f
  change rotateJet U s (scalarJets s f) ∈ scalarSpace s
  rw [rotateJet_test]
  exact (includeScalar s (rotationTest U f)).property

/-- Pull back a completed physical scalar slot by the inverse orthogonal map. -/
def dirichletRotate (U : Rotation) (s : ℕ) : ScalarCompletion s →L[ℝ] ScalarCompletion s :=
  ((rotateJet U s).comp (scalarSpace s).subtypeL).codRestrict _ (rotateJet_mem U s)

private theorem dirichletRotate_test (U : Rotation) (s : ℕ) (f : Test) :
    dirichletRotate U s (includeScalar s f) = includeScalar s (rotationTest U f) := by
  apply Subtype.ext
  exact rotateJet_test U s f

private def rotationCount (s : ℕ) : ℝ :=
  ∑ a : Orders s, (Fintype.card (Fin a.1.val → Axis) : ℝ) * Fintype.card Axis

private theorem rotateJet_component_bound (U : Rotation) {s : ℕ} (v : Jets s)
    (a : Orders s) (i j : Axis) :
    ‖rotateJet U s v a (i,j)‖ ≤ rotationCount s * ‖v‖ := by
  rw [rotateJet_apply]
  calc
    _ ≤ ∑ b : Fin a.1.val → Axis, ∑ l : Axis, ‖v‖ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)
      rw [norm_smul, norm_mul, rotationL2_norm]
      have hcoeff : ‖rotationJetCoefficient U a.2 b‖ * ‖(U.symm (axis i)) l‖ ≤ 1 := by
        exact (mul_le_mul_of_nonneg_right (rotationJetCoefficient_bound U a.2 b) (norm_nonneg _)).trans
          (by simpa only [one_mul] using rotation_axis_entry_bound U.symm i l)
      exact (mul_le_of_le_one_left (norm_nonneg _) hcoeff).trans
        ((PiLp.norm_apply_le (v ⟨a.1,b⟩) (l,j)).trans (PiLp.norm_apply_le v ⟨a.1,b⟩))
    _ = ((Fintype.card (Fin a.1.val → Axis) : ℝ) * Fintype.card Axis) * ‖v‖ := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      unfold rotationCount
      exact Finset.single_le_sum
        (f := fun a : Orders s => (Fintype.card (Fin a.1.val → Axis) : ℝ) * Fintype.card Axis)
        (fun _ _ => by positivity) (Finset.mem_univ a)

private def rotationBound (s : ℕ) : ℝ :=
  ‖(PiLp.continuousLinearEquiv 2 ℝ (fun _ : Orders s => TensorL2)).symm.toContinuousLinearMap‖ *
  ‖(PiLp.continuousLinearEquiv 2 ℝ (fun _ : Axis × Axis => RealL2)).symm.toContinuousLinearMap‖ *
  rotationCount s

/-- At each derivative order one constant bounds the physical pullback
uniformly over the whole orthogonal group. -/
theorem dirichletRotate_uniform_opNorm (s : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ U : Rotation, ‖dirichletRotate U s‖ ≤ C := by
  have hCount : 0 ≤ rotationCount s := Finset.sum_nonneg (fun _ _ => by positivity)
  have hC : 0 ≤ rotationBound s := by unfold rotationBound; positivity
  refine ⟨rotationBound s, hC, fun U => ?_⟩
  apply ContinuousLinearMap.opNorm_le_bound _ hC
  intro u
  change ‖rotateJet U s u.val‖ ≤ rotationBound s * ‖u.val‖
  let A := (PiLp.continuousLinearEquiv 2 ℝ
    (fun _ : Orders s => TensorL2)).symm.toContinuousLinearMap
  let B := (PiLp.continuousLinearEquiv 2 ℝ
    (fun _ : Axis × Axis => RealL2)).symm.toContinuousLinearMap
  let R := rotateJet U s u.val
  have hbase : 0 ≤ rotationCount s * ‖u.val‖ := by positivity
  have hRow (a : Orders s) : ‖R a‖ ≤ ‖B‖ * (rotationCount s * ‖u.val‖) := by
    change ‖B (fun ij => R a ij)‖ ≤ _
    refine (B.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    exact (pi_norm_le_iff_of_nonneg hbase).mpr fun ⟨i,j⟩ =>
      rotateJet_component_bound U u.val a i j
  calc
    ‖R‖ = ‖A (fun a => R a)‖ := rfl
    _ ≤ ‖A‖ * (‖B‖ * (rotationCount s * ‖u.val‖)) := by
      refine (A.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      exact (pi_norm_le_iff_of_nonneg (by positivity)).mpr hRow
    _ = _ := by unfold rotationBound; ring

/-- Pointwise physical pullback, with exactly the same order-four
representative as the local stationary graph. -/
theorem dirichletValue_rotate (U : Rotation) (s : ℕ) (u : ScalarCompletion (s+2)) (x : Space3) :
    dirichletValue s (dirichletRotate U (s+2) u) x = dirichletValue s u (U.symm x) := by
  let ev (x : Space3) := BoundedContinuousFunction.evalCLM ℝ x ∘L dirichletValue s
  change ev x (dirichletRotate U (s+2) u) = ev (U.symm x) u
  refine (dense_scalar (s+2)).induction_on u
    (isClosed_eq ((ev x).continuous.comp (dirichletRotate U (s+2)).continuous)
      (ev (U.symm x)).continuous) ?_
  intro f
  change dirichletValue s (dirichletRotate U (s+2) (includeScalar (s+2) f)) x =
    dirichletValue s (includeScalar (s+2) f) (U.symm x)
  rw [dirichletRotate_test, dirichletValue_test, dirichletValue_test]
  rfl

private theorem rotation_symm_coordinate (U : Rotation) (x : Space3) (i : Axis) :
    (U.symm x) i = ⟪U (axis i), x⟫_ℝ := by
  rw [U.inner_map_eq_flip]
  simp only [axis, EuclideanSpace.inner_single_left, conj_trivial, one_mul]

private theorem rotation_symm_joint_continuous {α : Type*} [TopologicalSpace α]
    (U : α → Rotation) (hU : ∀ i : Axis, Continuous (fun t => U t (axis i))) :
    Continuous (fun p : α × Space3 => (U p.1).symm p.2) := by
  let E := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Axis => ℝ)
  change Continuous (fun p : α × Space3 => E.symm (fun i => ((U p.1).symm p.2) i))
  apply E.symm.continuous.comp
  apply continuous_pi
  intro i
  simp only [rotation_symm_coordinate]
  exact ((hU i).comp continuous_fst).inner continuous_snd

private theorem rotationL2_continuous {α : Type*} [TopologicalSpace α]
    (U : α → Rotation) (hU : ∀ i : Axis, Continuous (fun t => U t (axis i)))
    (f : α → RealL2) (hf : Continuous f) :
    Continuous (fun t => rotationL2 (U t) (f t)) := by
  let g (t : α) : C(Space3, Space3) := ⟨(U t).symm, (U t).symm.continuous⟩
  have hg : Continuous g :=
    ContinuousMap.continuous_of_continuous_uncurry g (rotation_symm_joint_continuous U hU)
  exact hf.compMeasurePreservingLp hg (fun t => (U t).symm.measurePreserving) (by norm_num)

private theorem rotation_symm_axis_continuous {α : Type*} [TopologicalSpace α]
    (U : α → Rotation) (hU : ∀ i : Axis, Continuous (fun t => U t (axis i))) (i j : Axis) :
    Continuous (fun t => ((U t).symm (axis i)) j) := by
  simp only [rotation_symm_coordinate]
  exact (hU j).inner continuous_const

/-- The completed pullback is strongly continuous along every continuous
orthogonal path. It also acts continuously on a varying scalar slot. The
path hypothesis is continuity on the three coordinate axes. -/
theorem continuous_dirichletRotate {α : Type*} [TopologicalSpace α] (s : ℕ)
    (U : α → Rotation) (hU : ∀ i : Axis, Continuous (fun t => U t (axis i)))
    (u : α → ScalarCompletion s) (hu : Continuous u) :
    Continuous (fun t => dirichletRotate (U t) s (u t)) := by
  have hCoord (a : Orders s) (i j : Axis) :
      Continuous (fun t => rotateJet (U t) s (u t).val a (i,j)) := by
    simp only [rotateJet_apply]
    refine continuous_finsetSum _ fun b _ => continuous_finsetSum _ fun l _ => ?_
    have hCoeff : Continuous (fun t => rotationJetCoefficient (U t) a.2 b) :=
      continuous_finsetProd _ fun k _ => rotation_symm_axis_continuous U hU (a.2 k) (b k)
    have hRow : Continuous (fun t => (u t).val (⟨a.1, b⟩ : Orders s)) :=
      (PiLp.continuous_apply 2 (fun _ : Orders s => TensorL2) ⟨a.1, b⟩).comp
        (continuous_subtype_val.comp hu)
    have hF : Continuous (fun t => (u t).val ⟨a.1,b⟩ (l,j)) :=
      (PiLp.continuous_apply 2 (fun _ : Axis × Axis => RealL2) (l,j)).comp hRow
    exact (hCoeff.mul (rotation_symm_axis_continuous U hU i l)).smul (rotationL2_continuous U hU _ hF)
  have hJet : Continuous (fun t => rotateJet (U t) s (u t).val) := by
    let A := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Orders s => TensorL2)
    let B := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Axis × Axis => RealL2)
    change Continuous (fun t => A.symm (fun a => B.symm
      (fun ij => rotateJet (U t) s (u t).val a (ij.1,ij.2))))
    exact A.symm.continuous.comp (continuous_pi fun a =>
      B.symm.continuous.comp (continuous_pi fun ij => hCoord a ij.1 ij.2))
  exact hJet.subtype_mk _

@[simp] theorem dirichletRotate_refl (s : ℕ) (u : ScalarCompletion s) :
    dirichletRotate (LinearIsometryEquiv.refl ℝ Space3) s u = u := by
  refine (dense_scalar s).induction_on u
    (isClosed_eq (dirichletRotate _ s).continuous continuous_id) ?_
  intro f
  rw [dirichletRotate_test]
  congr 1

end QG.Scalar.Geometry.Dirichlet
