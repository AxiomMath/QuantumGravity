import QG.Scalar.BlackHoles.Binding.Receipts.ReceiptPrecursorSwapComparison
import QG.Scalar.Laboratory.Paths.PathMemoryComplete
import Mathlib.Analysis.Convex.Integral

/-! Finite Weyl approximation of the vacuum projection on the occupied axes. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology ComplexConjugate InnerProductSpace NNReal ENNReal

namespace QG.Scalar.Laboratory.MarkedDensity
open QG.ScalarModel QG.Recognition QG.Approximation QG.Scalar.Fields
open QG.Scalar.Binding.ReceiptPrecursorSwapComparison
open private resetVolume_real resetVolume_pos from QG.Scalar.Laboratory.Resets.ResetOrdinarySplit
open private average_vacuum_eq from QG.Scalar.Laboratory.Paths.PathMemoryComplete

variable {H : Hilbert} {n : ℕ}

private def gaussianDensity (n : ℕ) (z : PhaseSpace n) : ℝ≥0 :=
  ⟨weightG 1 z, (weightG_pos 1 z).le⟩

private theorem gaussianDensity_measurable : Measurable (gaussianDensity n) :=
  (weightG_continuous (n := n) 1).measurable.subtype_mk

private def gaussianMeasure (n : ℕ) : Measure (PhaseSpace n) :=
  volume.withDensity fun z => gaussianDensity n z

private instance : IsFiniteMeasure (gaussianMeasure n) := by
  refine ⟨?_⟩
  rw [gaussianMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have h := (hasFiniteIntegral_iff_norm (weightG (n := n) 1)).mp
    (weightG_int (n := n) one_pos).hasFiniteIntegral
  convert h using 2
  funext z
  rw [Real.norm_of_nonneg (weightG_pos 1 z).le]
  exact (ENNReal.ofReal_coe_nnreal (p := gaussianDensity n z)).symm

private instance : NeZero (gaussianMeasure n) := by
  refine ⟨fun h => ?_⟩
  have he := (withDensity_eq_zero_iff (μ := volume)
    gaussianDensity_measurable.coe_nnreal_ennreal.aemeasurable).mp h
  obtain ⟨z, hz⟩ := he.exists
  change ((gaussianDensity n z : ℝ≥0) : ℝ≥0∞) = 0 at hz
  exact (weightG_pos 1 z).ne' (congrArg NNReal.toReal (ENNReal.coe_eq_zero.mp hz))

private def hermitianWeyl (A : PlaneAction H n) (z : PhaseSpace n) : Op H :=
  (1 / 2 : ℝ) • (unitaryOp (A.W z) + unitaryOp (A.W (-z)))

private theorem star_unitaryOp_weyl (A : PlaneAction H n) (z : PhaseSpace n) :
    star (unitaryOp (A.W z)) = unitaryOp (A.W (-z)) := by
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_left ℂ
  intro u
  change ⟪u, (unitaryOp (A.W z)).adjoint v⟫_ℂ = _
  rw [ContinuousLinearMap.adjoint_inner_right]
  exact A.undo z u v

private theorem hermitianWeyl_selfAdjoint (A : PlaneAction H n) (z : PhaseSpace n) :
    IsSelfAdjoint (hermitianWeyl A z) := by
  change star (hermitianWeyl A z) = _
  unfold hermitianWeyl
  rw [star_smul, star_trivial, star_add, star_unitaryOp_weyl, star_unitaryOp_weyl, neg_neg, add_comm]

private theorem hermitianWeyl_norm_le (A : PlaneAction H n) (z : PhaseSpace n) :
    ‖hermitianWeyl A z‖ ≤ 1 := by
  have h (a : PhaseSpace n) : ‖unitaryOp (A.W a)‖ ≤ 1 :=
    (A.W a).toLinearIsometry.norm_toContinuousLinearMap_le
  rw [hermitianWeyl, norm_smul, Real.norm_of_nonneg (by norm_num : 0 ≤ (1 / 2 : ℝ))]
  exact (mul_le_mul_of_nonneg_left
    ((norm_add_le _ _).trans (add_le_add (h z) (h (-z)))) (by norm_num)).trans_eq (by norm_num)

private theorem hermitianWeyl_continuous (A : PlaneAction H n) (v : H.E) :
    Continuous (fun z => hermitianWeyl A z v) :=
  continuous_const.smul ((A.cont v).add ((A.cont v).comp continuous_neg))

private theorem gaussian_hermitianWeyl_integral (A : PlaneAction H n) (v : H.E) :
    ∫ z, hermitianWeyl A z v ∂gaussianMeasure n = A.average v := by
  rw [gaussianMeasure, integral_withDensity_eq_integral_smul gaussianDensity_measurable]
  let f : PhaseSpace n → H.E := fun z => weightG 1 z • A.W z v
  have hf : Integrable f := by
    apply ((weightG_int (n := n) one_pos).mul_const ‖v‖).mono'
      (((weightG_continuous (n := n) 1).smul (A.cont v)).aestronglyMeasurable)
    exact Eventually.of_forall fun z => by
      change ‖weightG 1 z • A.W z v‖ ≤ weightG 1 z * ‖v‖
      simp only [norm_smul, LinearIsometryEquiv.norm_map,
        Real.norm_of_nonneg (weightG_pos ..).le, le_refl]
  let E := LinearIsometryEquiv.neg ℝ (E := PhaseSpace n)
  have hfneg : Integrable (fun z => f (-z)) :=
    E.measurePreserving.integrable_comp_of_integrable hf
  have hneg : (∫ z, f (-z)) = ∫ z, f z :=
    E.measurePreserving.integral_comp E.toHomeomorph.measurableEmbedding f
  have h : (fun z => (gaussianDensity n z : ℝ) • hermitianWeyl A z v) =
      (fun z => (1 / 2 : ℝ) • (f z + f (-z))) := by
    funext z
    change weightG 1 z • ((1 / 2 : ℝ) • ((A.W z) v + (A.W (-z)) v)) = _
    rw [smul_comm (weightG 1 z) (1 / 2 : ℝ)]
    simp only [f, smul_add, weightG, norm_neg]
  change (∫ z, (gaussianDensity n z : ℝ) • hermitianWeyl A z v) = _
  rw [h, integral_smul, integral_add hf hfneg, hneg]
  change (1 / 2 : ℝ) • ((∫ z, f z) + ∫ z, f z) = ∫ z, (weightG 1 z : ℂ) • A.W z v
  simp only [f, Complex.coe_smul, ← two_smul ℝ, smul_smul]
  norm_num

private theorem gaussian_vacuum_average {ι : Type} [Fintype ι]
    (A : PlaneAction H n) (v : ι → H.E) :
    ∀ i, vacuumProjection A (v i) =
      ((gaussianMeasure n).real univ / (gVolume 1 n).re) •
        ((⨍ z, (fun j => hermitianWeyl A z (v j)) ∂gaussianMeasure n) i) := by
  intro i
  let μ := gaussianMeasure n
  let f : PhaseSpace n → ι → H.E := fun z j => hermitianWeyl A z (v j)
  have hf : Integrable f μ := by
    apply Integrable.of_bound (continuous_pi (fun i => hermitianWeyl_continuous A (v i))).aestronglyMeasurable ‖v‖
    exact Eventually.of_forall fun z => (pi_norm_le_iff_of_nonneg (norm_nonneg v)).mpr fun j => by
      simpa only [f, one_mul] using ((hermitianWeyl A z).le_of_opNorm_le
        (hermitianWeyl_norm_le A z) (v j)).trans (by simpa only [one_mul] using norm_le_pi_norm v j)
  have happ : ((∫ z, f z ∂μ) : ι → H.E) i = ∫ z, f z i ∂μ :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => H.E) i).integral_comp_comm hf).symm
  have hmass : μ.real univ ≠ 0 := measureReal_univ_ne_zero
  have hcoef : ((gVolume 1 n)⁻¹ : ℂ) = (((gVolume 1 n).re)⁻¹ : ℝ) := by
    rw [Complex.ofReal_inv, resetVolume_real]
  change (gVolume 1 n)⁻¹ • A.average (v i) = (_ / _) • (⨍ z, f z ∂μ) i
  rw [hcoef, Complex.coe_smul, average_eq, Pi.smul_apply, happ, gaussian_hermitianWeyl_integral,
    div_eq_mul_inv, smul_smul, mul_comm (μ.real univ), mul_assoc,
    mul_inv_cancel₀ hmass, mul_one]

/-- The Gaussian vacuum projection is a bounded strong-star limit of
finite Weyl combinations. The temporary bound is the normalized Gaussian
mass, before enforcing the operator unit ball. -/
theorem vacuumProjection_finite_approx (A : PlaneAction H n)
    (S : StarSubalgebra ℂ (Op H)) (hW : ∀ z, unitaryOp (A.W z) ∈ S)
    {ι : Type} [Fintype ι] (v : ι → H.E) {ε : ℝ} (hε : 0 < ε) :
    ∃ U ∈ S, IsSelfAdjoint U ∧ ‖U‖ ≤ (gaussianMeasure n).real univ / (gVolume 1 n).re ∧
      ∀ i, ‖U (v i) - vacuumProjection A (v i)‖ < ε := by
  let μ := gaussianMeasure n
  let c := μ.real univ / (gVolume 1 n).re
  have hc : 0 < c := div_pos measureReal_univ_pos (resetVolume_pos n)
  let f : PhaseSpace n → ι → H.E := fun z i => hermitianWeyl A z (v i)
  have hf : Integrable f μ := by
    apply Integrable.of_bound (continuous_pi (fun i => hermitianWeyl_continuous A (v i))).aestronglyMeasurable ‖v‖
    exact Eventually.of_forall fun z => (pi_norm_le_iff_of_nonneg (norm_nonneg v)).mpr fun j =>
      ((hermitianWeyl A z).le_of_opNorm_le (hermitianWeyl_norm_le A z) (v j)).trans
        (by simpa only [one_mul] using norm_le_pi_norm v j)
  have hav := ((convex_convexHull ℝ (range f)).closure).average_mem isClosed_closure
    (Eventually.of_forall fun z => subset_closure (subset_convexHull ℝ _ (mem_range_self z))) hf
  obtain ⟨x, hx, hdist⟩ := Metric.mem_closure_iff.mp hav (ε / c) (div_pos hε hc)
  obtain ⟨κ, _, w, y, hw, hsum, hy, rfl⟩ := mem_convexHull_iff_exists_fintype.mp hx
  choose z hz using hy
  let U := c • ∑ a, w a • hermitianWeyl A (z a)
  have hmem (a : κ) : hermitianWeyl A (z a) ∈ S := by
    unfold hermitianWeyl
    exact S.smul_mem (S.add_mem (hW (z a)) (hW (-z a))) (((1 / 2 : ℝ) : ℂ))
  refine ⟨U, S.smul_mem (S.sum_mem fun a _ => S.smul_mem (hmem a) ((w a : ℝ) : ℂ)) (c : ℂ),
    ?_, ?_, ?_⟩
  · change star U = U
    dsimp only [U]
    simp only [star_smul, star_trivial, star_sum]
    exact congrArg (c • ·) (Finset.sum_congr rfl fun a _ =>
      congrArg (w a • ·) (hermitianWeyl_selfAdjoint A (z a)))
  · change ‖c • ∑ a, w a • hermitianWeyl A (z a)‖ ≤ c
    rw [norm_smul, Real.norm_of_nonneg hc.le]
    conv_rhs => rw [← mul_one c]
    apply mul_le_mul_of_nonneg_left _ hc.le
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun a _ => ?_).trans_eq hsum)
    rw [norm_smul, Real.norm_of_nonneg (hw a)]
    conv_rhs => rw [← mul_one (w a)]
    exact mul_le_mul_of_nonneg_left (hermitianWeyl_norm_le A _) (hw a)
  · intro i
    rw [dist_eq_norm, norm_sub_rev] at hdist
    have hi := (norm_le_pi_norm ((∑ a, w a • y a) - ⨍ z, f z ∂μ) i).trans_lt hdist
    rw [gaussian_vacuum_average A v i]
    change ‖c • (∑ a, w a • hermitianWeyl A (z a)) (v i) - c • (⨍ z, f z ∂μ) i‖ < ε
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg hc.le, ← lt_div_iff₀' hc]
    have he : (∑ a, w a • hermitianWeyl A (z a)) (v i) = (∑ a, w a • y a) i := by
      simp only [sum_apply, Finset.sum_apply, Pi.smul_apply]
      exact Finset.sum_congr rfl fun a _ => congrArg (w a • ·) (congrFun (hz a) i)
    simpa only [he, Pi.sub_apply] using hi

/-- A cyclic normalized Gaussian vacuum removes the multiplicity of the
physical Weyl-plane vacuum projection. -/
theorem vacuumProjection_rankOne (A : PlaneAction H n) (g : H.E)
    (hg : ∀ a, ⟪g, A.W a g⟫_ℂ = (weightG 1 a : ℂ))
    (ht : Total (fun a => A.W a g)) :
    vacuumProjection A = InnerProductSpace.rankOne ℂ g g := by
  let : CompleteSpace A.ground := A.ground_closed.completeSpace_coe
  have hg₀ : g ∈ A.ground := by
    have hav : A.average g ∈ A.ground :=
      Submodule.le_topologicalClosure _ (LinearMap.mem_range_self _ _)
    rw [average_vacuum_eq A g hg ht] at hav
    have hn : gVolume 1 n ≠ 0 := by
      rw [← resetVolume_real]
      exact Complex.ofReal_ne_zero.mpr (resetVolume_pos n).ne'
    simpa only [inv_smul_smul₀ hn] using A.ground.smul_mem (gVolume 1 n)⁻¹ hav
  have hground (u : H.E) (hu : u ∈ A.ground) : u = ⟪g,u⟫_ℂ • g := by
    apply eqByTotal ht
    intro a
    have h := A.vacuum (⟨g,hg₀⟩ : A.spectator.E) ⟨u,hu⟩ (-a)
    change ⟪g, A.W (-a) u⟫_ℂ = (weightG 1 (-a) : ℂ) * ⟪g,u⟫_ℂ at h
    rw [A.undo, h, inner_smul_right, A.undo, hg, mul_comm]
  rw [vacuumProjection_eq]
  ext v
  apply A.ground.eq_starProjection_of_mem_of_inner_eq_zero
  · exact A.ground.smul_mem _ hg₀
  · intro u hu
    rw [inner_eq_zero_symm, inner_sub_right, InnerProductSpace.rankOne_apply]
    conv_lhs => arg 1; rw [hground u hu]
    simp only [inner_smul_left, inner_smul_right]
    change conj ⟪g,u⟫_ℂ * _ - _ = 0
    rw [inner_conj_symm]
    ring

end QG.Scalar.Laboratory.MarkedDensity
