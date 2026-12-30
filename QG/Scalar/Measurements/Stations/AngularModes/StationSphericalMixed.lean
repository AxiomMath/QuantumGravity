import QG.Scalar.BlackHoles.Microscopic.Partners.PartnerAngularRotation
import QG.Scalar.BlackHoles.Records.Outgoing.EntranceAxialGeometryRotation
import QG.Scalar.BlackHoles.Binding.Vacancies.VacancyOrbit

/-! Rotation and reflection of the mixed spherical moments. -/

noncomputable section

open MeasureTheory Metric QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null QG.Geometry
open scoped InnerProductSpace

set_option autoImplicit false

namespace QG.Scalar.Measurements.Stations

open QG.Scalar.Records
open private angularSphereMap angularSphereMap_measurePreserving from QG.Scalar.BlackHoles.Microscopic.Partners.PartnerAngularRotation
open private rotationInv from QG.Scalar.BlackHoles.Binding.Vacancies.VacancyOrbit

local instance stationSphericalSolidFinite : IsFiniteMeasure solid := by
  unfold solid
  infer_instance

local instance stationSphericalAngleCompact : CompactSpace Angle :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space3) 1)

private theorem stationSolid_integral_comp (e : Space3 ≃ₗᵢ[ℝ] Space3) (w : Angle → ℝ) :
    (∫ n, w (angularSphereMap e n) ∂solid) = ∫ n, w n ∂solid := by
  let U : Angle ≃ₜ Angle := e.toHomeomorph.subtype (fun n => by
    change n ∈ sphere (0 : Space3) 1 ↔ e n ∈ sphere (0 : Space3) 1
    rw [mem_sphere_zero_iff_norm, mem_sphere_zero_iff_norm, e.norm_map])
  exact (angularSphereMap_measurePreserving e).integral_comp
    U.toMeasurableEquiv.measurableEmbedding w

private theorem stationOddCurl_apply (Y : Function3) (x : Space3) (i : Axis) :
    oddCurl Y x i = ∑ a, -(crossMatrix x i a) * ∑ b, Project x a b * partialD Y b x := rfl

private theorem stationOddCurl_continuous {Y : Function3} (hY : ContDiff ℝ 1 Y) :
    Continuous (fun n : Angle => oddCurl Y n.val) := by
  have hCoord (i : Axis) : Continuous (fun n : Angle => n.val i) :=
    (PiLp.continuous_apply 2 (fun _ : Axis => ℝ) i).comp continuous_subtype_val
  have hCross (i a : Axis) : Continuous (fun n : Angle => crossMatrix n.val i a) := by
    fin_cases i <;> fin_cases a <;> simp only [crossMatrix, Matrix.cons_val', Matrix.of_apply] <;> fun_prop
  have hNorm (n : Angle) : ‖n.val‖ = 1 := mem_sphere_zero_iff_norm.mp n.property
  have hProject (a b : Axis) : Continuous (fun n : Angle => Project n.val a b) := by
    simp only [Project, Matrix.of_apply, hNorm, one_pow, div_one]
    exact continuous_const.sub ((hCoord a).mul (hCoord b))
  apply (PiLp.continuous_toLp 2 (fun _ : Axis => ℝ)).comp
  apply continuous_pi
  intro i
  change Continuous (fun n : Angle => oddCurl Y n.val i)
  simp only [stationOddCurl_apply]
  exact continuous_finsetSum _ fun a _ => (hCross i a).neg.mul <|
    continuous_finsetSum _ fun b _ => (hProject a b).mul
      ((partialD_smooth (m := 0) hY b).continuous.comp continuous_subtype_val)

private theorem stationOddCurl_sum {ι : Type*} [Fintype ι] (c : ι → ℝ)
    (Y : ι → Function3) (hY : ∀ k, Differentiable ℝ (Y k)) (x : Space3) :
    oddCurl (fun p => ∑ k, c k * Y k p) x = ∑ k, c k • oddCurl (Y k) x := by
  ext i
  change oddCurl (fun p => ∑ k, c k * Y k p) x i = (∑ k, c k • oddCurl (Y k) x) i
  have hD (b : Axis) :
      partialD (fun p => ∑ k, c k * Y k p) b x = ∑ k, c k * partialD (Y k) b x := by
    rw [partialD_sum Finset.univ (f := fun k p => c k * Y k p)
      (fun k _ => (hY k x).const_mul (c k)) b]
    simp only [partialD_scale]
  simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul,
    stationOddCurl_apply, hD, Finset.mul_sum]
  conv_lhs =>
    enter [2, a]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun a _ =>
    Finset.sum_congr rfl fun b _ => by ring

private theorem stationOddCurl_neg (H : Harmonics) (j : ModeIndex) (x : Space3) :
    oddCurl (H.atMode j) (-x) = ((-1 : ℝ)^j.degree) • oddCurl (H.atMode j) x := by
  let c : ℝ := (-1 : ℝ)^j.degree
  have hY : (fun y : Space3 => H.atMode j ((-1 : ℝ) • y)) = fun y => c * H.atMode j y :=
    funext (H.homogeneous j.degree j.component (-1))
  have hD (b : Axis) : partialD (H.atMode j) b (-x) = -c * partialD (H.atMode j) b x := by
    have he := congrFun (congrArg (fun Y => partialD Y b) hY) x
    have hChain : partialD (fun y : Space3 => H.atMode j ((-1 : ℝ) • y)) b x =
        -partialD (H.atMode j) b (-x) := by
      rw [partialD, fderiv_comp_smul]
      simp only [neg_one_smul, neg_apply, partialD]
    rw [hChain, partialD_scale] at he
    change -partialD (H.atMode j) b (-x) = c * partialD (H.atMode j) b x at he
    rw [neg_mul, ← he, neg_neg]
  have hCross (i a : Axis) : crossMatrix (-x) i a = -crossMatrix x i a := by
    fin_cases i <;> fin_cases a <;> simp [crossMatrix]
  have hProject (a b : Axis) : Project (-x) a b = Project x a b := by
    simp [Project]
  ext i
  change oddCurl (H.atMode j) (-x) i = (c • oddCurl (H.atMode j) x) i
  simp only [stationOddCurl_apply, PiLp.smul_apply, smul_eq_mul, hD, hCross, hProject, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

theorem stationSpherical_mixed (H : Harmonics) (R : QG.Scalar.Binding.VacancyRotation)
    (j : ModeIndex) (f g : Space3 → Space3) (hf : Continuous fun n : Angle => f n.val)
    (hg : ∀ n : Angle, g (R.val n.val) = R.val (f n.val)) :
    (∫ n : Angle, ⟪g n.val,oddCurl (H.atMode j) n.val⟫_ℝ ∂solid) =
      ∑ i, QG.Scalar.Microscopic.partnerAngularRotation H j.degree R.val j.component i *
        ∫ n : Angle, ⟪f n.val,oddCurl (H.Y j.degree i) n.val⟫_ℝ ∂solid := by
  have hY : Differentiable ℝ (H.atMode j) :=
    (H.smooth j.degree j.component 1).differentiable one_ne_zero
  have hRotate (n : Angle) :
      ⟪g (R.val n.val),oddCurl (H.atMode j) (R.val n.val)⟫_ℝ =
        ⟪f n.val,oddCurl (H.atMode j ∘ R.val) n.val⟫_ℝ := by
    have h := entrance_oddCurl_rotation (rotationInv R) hY (R.val n.val)
    change oddCurl (H.atMode j ∘ R.val) (R.val.symm (R.val n.val)) =
      R.val.symm (oddCurl (H.atMode j) (R.val n.val)) at h
    rw [R.val.symm_apply_apply] at h
    rw [hg, ← R.val.inner_map_map (f n.val) (oddCurl (H.atMode j ∘ R.val) n.val),
      h, R.val.apply_symm_apply]
  let c := QG.Scalar.Microscopic.partnerAngularRotation H j.degree R.val j.component
  have hRead : H.atMode j ∘ R.val = fun p => ∑ i, c i * H.Y j.degree i p :=
    funext (QG.Scalar.Microscopic.partnerAngularRotation_read H j.degree R.val j.component)
  rw [← stationSolid_integral_comp R.val (fun n => ⟪g n.val,oddCurl (H.atMode j) n.val⟫_ℝ)]
  change (∫ n : Angle, ⟪g (R.val n.val),oddCurl (H.atMode j) (R.val n.val)⟫_ℝ ∂solid) = _
  simp_rw [hRotate, hRead, stationOddCurl_sum c (H.Y j.degree)
    (fun i => (H.smooth j.degree i 1).differentiable one_ne_zero), inner_sum,
    real_inner_smul_right]
  rw [integral_finsetSum]
  · simp only [integral_const_mul, c]
  · intro i _
    exact ((hf.inner (stationOddCurl_continuous (H.smooth j.degree i 1))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).const_mul _

theorem stationSpherical_mixed_neg (H : Harmonics) (j : ModeIndex)
    (f g : Space3 → Space3) (hg : ∀ n : Angle, g (-n.val) = -f n.val) :
    (∫ n : Angle, ⟪g n.val,oddCurl (H.atMode j) n.val⟫_ℝ ∂solid) =
      -((-1 : ℝ)^j.degree) * ∫ n : Angle, ⟪f n.val,oddCurl (H.atMode j) n.val⟫_ℝ ∂solid := by
  let e := LinearIsometryEquiv.neg ℝ (E := Space3)
  rw [← stationSolid_integral_comp e (fun n => ⟪g n.val,oddCurl (H.atMode j) n.val⟫_ℝ)]
  change (∫ n : Angle, ⟪g (-n.val),oddCurl (H.atMode j) (-n.val)⟫_ℝ ∂solid) = _
  simp_rw [hg, stationOddCurl_neg, real_inner_smul_right, inner_neg_left, mul_neg, ← neg_mul]
  exact integral_const_mul _ _

end QG.Scalar.Measurements.Stations
