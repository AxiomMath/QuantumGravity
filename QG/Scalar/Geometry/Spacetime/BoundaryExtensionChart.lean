import QG.Scalar.Geometry.Spacetime.VerticalBoundarySmooth
import QG.Scalar.Geometry.Spacetime.HarmonicPatchChart

/-! An invertible boundary derivative gives a smooth local coordinate chart. -/

noncomputable section
open Set Matrix
open scoped ContDiff Matrix.Norms.Frobenius

namespace QG.Scalar.Geometry
open QG.ScalarModel QG.Canonical.CommonDevelopment Gauge

private theorem derivative_isBijective_of_det {L : Four →L[ℝ] Four}
    (hL : IsUnit (matrixOf L).det) : Function.Bijective L := by
  have hk (x : Four) (hx : L x = 0) : x = 0 := by
    have he : matrixOf L *ᵥ at4 x = 0 := by
      funext i
      have h := congrArg (coordinate i) ((linear_expansion L x).symm.trans hx)
      simpa only [map_sum, map_smul, coordinate_apply, mulVec, dotProduct, matrixOf_apply,
        smul_eq_mul, mul_comm, map_zero, Pi.zero_apply] using h
    have he' : at4 x = 0 := by
      have h := congrArg (fun y => (matrixOf L)⁻¹ *ᵥ y) he
      simpa only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hL, Matrix.one_mulVec, Matrix.mulVec_zero] using h
    rw [← unit_expansion x, he']
    simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero]
  have hi : Function.Injective L := (injective_iff_map_eq_zero L.toLinearMap).mpr hk
  exact ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩

/-- A regular map on an open neighborhood with an invertible Jacobian there
admits a local chart with the same regularity, including order infinity. -/
theorem exists_boundary_extension_chart_order {H : Four → Four} {U : Set Four} {u : Four}
    (hU : IsOpen U) (hu : u ∈ U) {n : ℕ∞ω} (hn : n ≠ 0)
    (hH : ContDiffOn ℝ n H U) (hJ : IsUnit (jacobian H u).det) :
    ∃ C : OpenPartialHomeomorph Four Four,
      u ∈ C.source ∧ C.source ⊆ U ∧ EqOn C H C.source ∧
      ContDiffOn ℝ n C C.source ∧ ContDiffOn ℝ n C.symm C.target := by
  have hAt {p : Four} (hp : p ∈ U) : ContDiffAt ℝ n H p := (hH p hp).contDiffAt (hU.mem_nhds hp)
  have hJac : ContinuousOn (jacobian H) U := by
    intro p hp
    apply ContinuousAt.continuousWithinAt
    apply continuousAt_pi.mpr
    intro i
    apply continuousAt_pi.mpr
    intro j
    have hDer := (hAt hp).continuousAt_fderiv hn
    have hEntry : ContinuousAt (fun x => coordinate i (fderiv ℝ H x (unit4 j))) p :=
      (coordinate i).continuous.continuousAt.comp (hDer.clm_apply continuousAt_const)
    simpa only [coordinate_apply,jacobian,matrixOf_apply] using hEntry
  have hDet : ContinuousOn (fun p => (jacobian H p).det) U :=
    continuous_id.matrix_det.comp_continuousOn hJac
  let T := U ∩ (fun p => (jacobian H p).det) ⁻¹' ({0}ᶜ : Set ℝ)
  have hT : IsOpen T := hDet.isOpen_inter_preimage hU isClosed_singleton.isOpen_compl
  have huT : u ∈ T := ⟨hu,(isUnit_iff_ne_zero.mp hJ)⟩
  let e (p : Four) (hp : IsUnit (jacobian H p).det) : Four ≃L[ℝ] Four :=
    (LinearEquiv.ofBijective (fderiv ℝ H p).toLinearMap (derivative_isBijective_of_det hp)).toContinuousLinearEquiv
  have hDer {p : Four} (hp : p ∈ U) (hpJ : IsUnit (jacobian H p).det) :
      HasFDerivAt H (e p hpJ : Four →L[ℝ] Four) p := ((hAt hp).differentiableAt hn).hasFDerivAt
  let C := (hAt hu).toOpenPartialHomeomorph H (hDer hu hJ) hn
  let C' := C.restrOpen T hT
  have huC : u ∈ C.source := (hAt hu).mem_toOpenPartialHomeomorph_source (hDer hu hJ) hn
  have hCU : C'.source ⊆ U := fun _ hp => hp.2.1
  refine ⟨C',⟨huC,huT⟩,hCU,fun _ _ => rfl,hH.mono hCU,?_⟩
  intro q hq
  have hp := C'.map_target hq
  have hpJ : IsUnit (jacobian H (C'.symm q)).det := isUnit_iff_ne_zero.mpr hp.2.2
  exact (C'.contDiffAt_symm hq (hDer hp.2.1 hpJ) (hAt hp.2.1)).contDiffWithinAt

/-- The finite-order version of the local boundary chart. -/
theorem exists_boundary_extension_chart {H : Four → Four} {U : Set Four} {u : Four}
    (hU : IsOpen U) (hu : u ∈ U) {n : ℕ} (hn : 0 < n)
    (hH : ContDiffOn ℝ n H U) (hJ : IsUnit (jacobian H u).det) :
    ∃ C : OpenPartialHomeomorph Four Four,
      u ∈ C.source ∧ C.source ⊆ U ∧ EqOn C H C.source ∧
      ContDiffOn ℝ n C C.source ∧ ContDiffOn ℝ n C.symm C.target :=
  exists_boundary_extension_chart_order hU hu (by exact_mod_cast hn.ne') hH hJ

end QG.Scalar.Geometry
