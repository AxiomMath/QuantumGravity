import QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciChartFields
import QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciTensorDivergence

/-! Radial chart differentiation and restriction of angular derivatives to a cut. -/

noncomputable section

open Filter Set QG.ScalarModel QG.ScalarModel.Null
open QG.Scalar.Geometry.Gauge (coordinate d4_mul)
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open private base radius stereo stereoTangent stereoTangent_apply stereoNum stereoNumD
  stereographicDenominator coord_unit dconst dcoord df4 dd4 stereo_smooth
  from QG.Scalar.Measurements.NullFaces.Charts.FacePastAngularEinstein
open private flatRicci_directions flatRicci_tangent_zero
  from QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciRadial
open private flatRicci_rotatedTangent_differentiable from QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciTensorDivergence

set_option autoImplicit false
set_option maxHeartbeats 1100000

private theorem flatRicci_chartCut_contDiffAt (O : Space3 ≃ₗᵢ[ℝ] Space3) (p : Four) :
    ContDiffAt ℝ 2 (flatRicciChartCut O) p := by
  have hbase : ContDiffAt ℝ 2 base p :=
    ((coordinate 0).prod (coordinate 1)).contDiff.contDiffAt
  have hn : ContDiffAt ℝ 2 (fun q => O (stereo q)) p :=
    O.toLinearIsometry.toContinuousLinearMap.contDiff.contDiffAt.comp p
      (stereo_smooth.contDiffAt.of_le (by norm_num))
  exact hbase.prodMk hn

private theorem flatRicci_chartTangent_contDiffAt (O : Space3 ≃ₗᵢ[ℝ] Space3) (i : Index)
    (p : Four) : ContDiffAt ℝ 2 (fun q => O (stereoTangent i q)) p :=
  O.toLinearIsometry.toContinuousLinearMap.contDiff.contDiffAt.comp p
    (((stereo_smooth.fderiv_right (m := 2) (by norm_num)).clm_apply contDiff_const).contDiffAt)

private theorem flatRicci_d4_sum {ι : Type*} [Fintype ι]
    {F : ι → Four → ℝ} {p : Four} (h : ∀ i, DifferentiableAt ℝ (F i) p) (j : Index) :
    d4 (fun q => ∑ i, F i q) j p = ∑ i, d4 (F i) j p := by
  rw [d4,(HasFDerivAt.fun_sum (u := Finset.univ) fun i _ => (h i).hasFDerivAt).fderiv,sum_apply]
  rfl

private theorem flatRicci_stereoTangent_radialLine (i : Index) (p : Four) (t : ℝ) :
    stereoTangent i (p+t • unit4 1) = stereoTangent i p := by
  have hco (j : Index) (hj : j = 2 ∨ j = 3) : coordinate j (p+t • unit4 1) = coordinate j p := by
    rw [map_add,map_smul,coord_unit]
    rcases hj with rfl | rfl <;> norm_num
  ext k : 1
  rw [stereoTangent_apply,stereoTangent_apply]
  simp only [stereoNum,stereoNumD,stereographicDenominator,hco 2 (Or.inl rfl),hco 3 (Or.inr rfl)]

private theorem flatRicci_chartTangent_d4_radial (O : Space3 ≃ₗᵢ[ℝ] Space3)
    (i : Index) (k : Axis) (p : Four) : d4 (fun q => O (stereoTangent i q) k) 1 p = 0 := by
  have hDiff : DifferentiableAt ℝ (fun q => O (stereoTangent i q) k) p :=
    (EuclideanSpace.proj (𝕜 := ℝ) k).differentiableAt.comp p
      (flatRicci_rotatedTangent_differentiable O i p)
  refine dd4 hDiff ?_
  simpa only [flatRicci_stereoTangent_radialLine] using
    hasDerivAt_const (0 : ℝ) (O (stereoTangent i p) k)

/-- The radius derivative commutes with the joint chart read. -/
theorem flatRicci_d4_chartScalar_radial (O : Space3 ≃ₗᵢ[ℝ] Space3)
    {f : QuotientPoint × Space3 → ℝ} {p : Four}
    (hf : DifferentiableAt ℝ f (flatRicciChartCut O p)) :
    d4 (fun q => f (flatRicciChartCut O q)) 1 p =
      flatRicciCutDerivative f (flatRicciChartCut O p) := by
  unfold flatRicciChartCut
  rw [flatRicci_d4_cutRead O hf 1,flatRicci_tangent_zero _ _ (Or.inr rfl),map_zero]
  rfl

/-- The radius derivative acts only on the physical covector, since the
two angular chart legs depend solely on the stereographic coordinates. -/
theorem flatRicci_d4_chartCovector_radial (O : Space3 ≃ₗᵢ[ℝ] Space3)
    {m : Axis → QuotientPoint × Space3 → ℝ} {p : Four}
    (hm : ∀ k, DifferentiableAt ℝ (m k) (flatRicciChartCut O p)) (i : Index) :
    d4 (flatRicciCovectorChart O m i) 1 p =
      flatRicciCovectorChart O (fun k => flatRicciCutDerivative (m k)) i p := by
  let t (k : Axis) (q : Four) := O (stereoTangent i q) k
  let f (k : Axis) (q : Four) := m k (flatRicciChartCut O q)
  have ht (k : Axis) : DifferentiableAt ℝ (t k) p :=
    (EuclideanSpace.proj (𝕜 := ℝ) k).differentiableAt.comp p
      (flatRicci_rotatedTangent_differentiable O i p)
  have hf (k : Axis) : DifferentiableAt ℝ (f k) p :=
    (hm k).comp p ((flatRicci_chartCut_contDiffAt O p).differentiableAt two_ne_zero)
  have hF (k : Axis) : DifferentiableAt ℝ (fun q => t k q * f k q) p := (ht k).fun_mul (hf k)
  change d4 (fun q => ∑ k : Axis, t k q * f k q) 1 p = _
  rw [flatRicci_d4_sum hF]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [d4_mul (ht k) (hf k)]
  change d4 (fun q => O (stereoTangent i q) k) 1 p * _ + _ *
    d4 (fun q => m k (flatRicciChartCut O q)) 1 p = _
  rw [flatRicci_chartTangent_d4_radial,flatRicci_d4_chartScalar_radial O (hm k),zero_mul,zero_add]

/-- The radius derivative of a pulled-back normalized block differentiates
its physical angular entries without changing either chart leg. -/
theorem flatRicci_d4_chartBlock_radial (O : Space3 ≃ₗᵢ[ℝ] Space3)
    {B : QuotientPoint × Space3 → Mat3} {p : Four}
    (hB : ∀ k l, DifferentiableAt ℝ (fun q => B q k l) (flatRicciChartCut O p)) (i j : Index) :
    d4 (flatRicciBlockChart O B i j) 1 p =
      flatRicciBlockChart O (fun q => Matrix.of fun k l =>
        flatRicciCutDerivative (fun w => B w k l) q) i j p := by
  let t (i : Index) (k : Axis) (q : Four) := O (stereoTangent i q) k
  let f (k l : Axis) (q : Four) := B (flatRicciChartCut O q) k l
  have ht (i : Index) (k : Axis) : DifferentiableAt ℝ (t i k) p :=
    (EuclideanSpace.proj (𝕜 := ℝ) k).differentiableAt.comp p
      (flatRicci_rotatedTangent_differentiable O i p)
  have hf (k l : Axis) : DifferentiableAt ℝ (f k l) p :=
    (hB k l).comp p ((flatRicci_chartCut_contDiffAt O p).differentiableAt two_ne_zero)
  have hF (k l : Axis) : DifferentiableAt ℝ (fun q => t i k q * f k l q * t j l q) p :=
    ((ht i k).fun_mul (hf k l)).fun_mul (ht j l)
  change d4 (fun q => ∑ k : Axis, ∑ l : Axis, t i k q * f k l q * t j l q) 1 p = _
  rw [flatRicci_d4_sum (fun k => DifferentiableAt.fun_sum (fun l (_ : l ∈ Finset.univ) => hF k l))]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [flatRicci_d4_sum (hF k)]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [d4_mul ((ht i k).fun_mul (hf k l)) (ht j l),d4_mul (ht i k) (hf k l)]
  have ht₀ (i : Index) (k : Axis) : d4 (t i k) 1 p = 0 :=
    flatRicci_chartTangent_d4_radial O i k p
  rw [ht₀,ht₀,zero_mul,mul_zero,zero_add,add_zero]
  change _ * d4 (fun q => B (flatRicciChartCut O q) k l) 1 p * _ = _
  rw [flatRicci_d4_chartScalar_radial O (hB k l)]
  rfl

private theorem flatRicci_chartCovector_contDiffAt (O : Space3 ≃ₗᵢ[ℝ] Space3)
    {m : Axis → QuotientPoint × Space3 → ℝ} {p : Four} {k : ℕ∞ω} (hk : k ≤ 2)
    (hm : ∀ i, ContDiffAt ℝ k (m i) (flatRicciChartCut O p)) (j : Index) :
    ContDiffAt ℝ k (flatRicciCovectorChart O m j) p := by
  refine ContDiffAt.sum fun i _ => ?_
  have ht : ContDiffAt ℝ k (fun q => O (stereoTangent j q) i) p :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt.comp p
      ((flatRicci_chartTangent_contDiffAt O j p).of_le hk)
  exact ht.mul ((hm i).comp p ((flatRicci_chartCut_contDiffAt O p).of_le hk))

private theorem flatRicci_chartBlock_contDiffAt (O : Space3 ≃ₗᵢ[ℝ] Space3)
    {B : QuotientPoint × Space3 → Mat3} {p : Four} {k : ℕ∞ω} (hk : k ≤ 2)
    (hB : ∀ i j, ContDiffAt ℝ k (fun q => B q i j) (flatRicciChartCut O p)) (i j : Index) :
    ContDiffAt ℝ k (flatRicciBlockChart O B i j) p := by
  refine ContDiffAt.sum fun a _ => ContDiffAt.sum fun b _ => ?_
  have ht (i : Index) (k' : Axis) : ContDiffAt ℝ k (fun q => O (stereoTangent i q) k') p :=
    (EuclideanSpace.proj (𝕜 := ℝ) k').contDiff.contDiffAt.comp p
      ((flatRicci_chartTangent_contDiffAt O i p).of_le hk)
  exact ((ht i a).mul ((hB a b).comp p ((flatRicci_chartCut_contDiffAt O p).of_le hk))).mul (ht j b)

/-- Two differentiable functions with equal restriction to a cut have
equal first angular derivatives along that cut. -/
theorem flatRicci_d4_angular_congr {F G : Four → ℝ} {p : Four} (i : Index) (hi : i = 2 ∨ i = 3)
    (hF : DifferentiableAt ℝ F p) (hG : DifferentiableAt ℝ G p)
    (hFG : ∀ q, base q = base p → F q = G q) : d4 F i p = d4 G i p := by
  have he (t : ℝ) : base (p+t • unit4 i) = base p := by
    rcases hi with rfl | rfl <;> simp [base,map_add,map_smul]
  exact (df4 hF).unique ((df4 hG).congr_of_eventuallyEq (.of_forall fun t => hFG _ (he t)))

/-- The second angular derivative has the same restriction property when
both functions are twice differentiable on an open chart germ. -/
theorem flatRicci_d4d4_angular_congr {F G : Four → ℝ} {p : Four} (i j : Index)
    (hi : i = 2 ∨ i = 3) (hj : j = 2 ∨ j = 3)
    (hF : ContDiffAt ℝ 2 F p) (hG : ContDiffAt ℝ 2 G p)
    (hFG : ∀ q, base q = base p → F q = G q) :
    d4 (d4 F j) i p = d4 (d4 G j) i p := by
  have hDF : DifferentiableAt ℝ (d4 F j) p :=
    ((hF.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt one_ne_zero
  have hDG : DifferentiableAt ℝ (d4 G j) p :=
    ((hG.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt one_ne_zero
  refine (df4 hDF).unique ((df4 hDG).congr_of_eventuallyEq ?_)
  have hl : ContinuousAt (fun t : ℝ => p+t • unit4 i) 0 :=
    (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
  have hF' : ∀ᶠ t : ℝ in 𝓝 0, ContDiffAt ℝ 2 F (p+t • unit4 i) := by
    apply hl.tendsto.eventually
    simpa only [zero_smul,add_zero] using hF.eventually (by simp)
  have hG' : ∀ᶠ t : ℝ in 𝓝 0, ContDiffAt ℝ 2 G (p+t • unit4 i) := by
    apply hl.tendsto.eventually
    simpa only [zero_smul,add_zero] using hG.eventually (by simp)
  filter_upwards [hF',hG'] with t hf hg
  have he : base (p+t • unit4 i) = base p := by
    rcases hi with rfl | rfl <;> simp [base,map_add,map_smul]
  exact flatRicci_d4_angular_congr j hj (hf.differentiableAt two_ne_zero)
    (hg.differentiableAt two_ne_zero) (fun q hq => hFG q (hq.trans he))

end QG.Scalar.Laboratory
