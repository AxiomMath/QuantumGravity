import QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleDisplacement
import QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleFreeTT

/-! The canonical screen variation projected onto the odd tensor row. -/

noncomputable section
open Filter MeasureTheory Set Matrix QG.ScalarModel QG.ScalarModel.Null
open scoped ContDiff InnerProductSpace Matrix Topology
open QG.Geometry (kappa_pos)

namespace QG.Scalar.Laboratory

open private screenVariation screenAxis freeVariationTensor
  from QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleScreenVariation
open private rayDisplacement from QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleDisplacement
open private freeMetricEntry from QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleMetricRegular
open private freePositionTT freePositionTT_smooth from QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleFreeTT
open private oddScreenPolynomial oddScreenPolynomial_eq oddScreenPolynomial_normal oddScreenPolynomial_smooth
  oddVectorPolynomial oddVectorPolynomial_eq oddVectorPolynomial_smooth
  from QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleSphereDivergence
open private project_as_rank_one project_transpose from QG.Scalar.BlackHoles.Barriers.RadialWaves.TensorAlgebra
open private quadrupoleMatrix from QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleCanonical

set_option maxHeartbeats 500000

private theorem oddQuadrupole_screenTangential (H : Harmonics) (j : Fin 5)
    {n : Space3} (hn : ‖n‖ = 1) :
    let S := tensorHarmonic H (oddQuadrupoleMode j) n
    Sᵀ = S ∧ Project n * S = S ∧ S * Project n = S := by
  let S := tensorHarmonic H (oddQuadrupoleMode j) n
  let C := (2 : ℝ) • quadrupoleMatrix H j
  have hS : Sᵀ = S := by
    rw [show S = _ from oddScreenPolynomial_eq H j hn]
    unfold oddScreenPolynomial
    simp only [transpose_smul, transpose_add, transpose_transpose, transpose_vecMulVec]
    abel
  have hnormal : n.ofLp ᵥ* S = 0 := by
    ext b
    change (∑ i : Axis, n i * S i b) = 0
    simp only [S, oddScreenPolynomial_eq H j hn, Matrix.smul_apply, smul_eq_mul]
    conv_lhs =>
      arg 2
      intro i
      rw [mul_left_comm]
    rw [← Finset.mul_sum, oddScreenPolynomial_normal C n hn b, mul_zero]
  have hPS : Project n * S = S := by
    rw [project_as_rank_one n hn, sub_mul, one_mul, vecMulVec_mul, hnormal, vecMulVec_zero, sub_zero]
  refine ⟨hS,hPS,?_⟩
  simpa only [transpose_mul, hS, project_transpose n hn] using congrArg Matrix.transpose hPS

private theorem screenAxis_entry (n : Space3) (hn : ‖n‖ = 1) (i a : Axis) :
    screenAxis n i a = Project n i a := by
  rw [project_as_rank_one n hn]
  simp only [screenAxis, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Matrix.sub_apply,
    vecMulVec_apply, Matrix.one_apply]
  have h (i a : Axis) : (axis i) a = if i = a then 1 else 0 := by
    by_cases e : i = a <;> simp [axis,e,Ne.symm]
  rw [h]

private theorem freeVariationTensor_screen (c : Constants) (z : Amp) (p : Four)
    (n : Space3) (hn : ‖n‖ = 1) (r : ℝ) (i j : Axis) :
    metricPair (freeVariationTensor c z p) (r • ((0,screenAxis n i) : Four))
      (r • ((0,screenAxis n j) : Four)) =
      r^2 * (Project n * Matrix.of (freeMetricEntry c z p) * Project n) i j := by
  simp only [metricPair, Fin.sum_univ_succ (n := 3), freeVariationTensor, Matrix.of_apply, Fin.cases_zero,
    Fin.cases_succ, at4, zero_mul, Finset.sum_const_zero, add_zero, zero_add, Prod.smul_mk,
    PiLp.smul_apply, smul_eq_mul, screenAxis_entry n hn]
  rw [Matrix.mul_apply, Finset.mul_sum, Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => by
    simp only [Matrix.mul_apply, Matrix.of_apply, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by
      have h : Project n j b = Project n b j := by
        exact congrFun (congrFun (project_transpose n hn) b) j
      rw [h]
      ring

private theorem screen_inner_sum (S : Mat3) (n : Space3) (hn : ‖n‖ = 1)
    (hSP : S * Project n = S) (i : Axis) (v : Space3) :
    (∑ j : Axis, S i j * ⟪v,screenAxis n j⟫_ℝ) = ∑ b : Axis, S i b * v b := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
    screenAxis_entry n hn, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  calc
    _ = ∑ j : Axis, (S i j * Project n j b) * v b := by
      exact Finset.sum_congr rfl fun j _ => (mul_assoc (S i j) (Project n j b) (v b)).symm
    _ = _ := by
      rw [← Finset.sum_mul]
      change (S * Project n) i b * v b = _
      rw [hSP]

private theorem screenVariation_contract (c : Constants) (I : Band) (z : Amp) (U : ℝ → Rays)
    (H : Harmonics) (j : Fin 5) (n : Angle) (r : ℝ) :
    let p : Four := (2 * I.center - r,r • n.val)
    let S := tensorHarmonic H (oddQuadrupoleMode j) n.val
    let J (m : Space3) := rayDisplacement U (m,r)
    dot3 (screenVariation c I z U n.val r) S =
      r^2 * dot3 (Matrix.of (freeMetricEntry c z p)) S +
        2 * r * ∑ i : Axis, ∑ b : Axis, S i b * (fderiv ℝ J n.val (screenAxis n.val i)).2 b := by
  intro p S J
  have hn := mem_sphere_zero_iff_norm.mp n.property
  obtain ⟨hS,hPS,hSP⟩ := oddQuadrupole_screenTangential H j hn
  let P := Project n.val
  let B := Matrix.of (freeMetricEntry c z p)
  let W (i : Axis) := (fderiv ℝ J n.val (screenAxis n.val i)).2
  change dot3 _ S = r^2 * dot3 B S + 2*r*∑ i, ∑ b, S i b * W i b
  have hB : dot3 (P * B * P) S = dot3 B S := by
    rw [QG.Scalar.Barriers.dot3_eq_trace, QG.Scalar.Barriers.dot3_eq_trace, transpose_mul,
      transpose_mul, show Pᵀ = P from project_transpose n.val hn,
      Matrix.mul_assoc P (Bᵀ * P) S, Matrix.mul_assoc Bᵀ P S, show P * S = S from hPS,
      Matrix.trace_mul_comm P, Matrix.mul_assoc Bᵀ S P, show S * P = S from hSP]
  have hEq (i b : Axis) : screenVariation c I z U n.val r i b * S i b =
      r^2 * ((P * B * P) i b * S i b) +
      r * (S i b * ⟪W i,screenAxis n.val b⟫_ℝ) +
      r * (S i b * ⟪W b,screenAxis n.val i⟫_ℝ) := by
    change (metricPair (freeVariationTensor c z p)
      (r • ((0,screenAxis n.val i) : Four)) (r • ((0,screenAxis n.val b) : Four)) +
      minkowski (fderiv ℝ J n.val (screenAxis n.val i)) (r • ((0,screenAxis n.val b) : Four)) +
      minkowski (r • ((0,screenAxis n.val i) : Four)) (fderiv ℝ J n.val (screenAxis n.val b))) * _ = _
    rw [freeVariationTensor_screen c z p n.val hn]
    simp only [minkowski, Prod.smul_mk, smul_zero, neg_zero, mul_zero, zero_mul, zero_add,
      real_inner_smul_left, real_inner_smul_right]
    change (r^2 * (P*B*P) i b + r * ⟪W i,screenAxis n.val b⟫_ℝ +
      r * ⟪screenAxis n.val i,W b⟫_ℝ) * _ = _
    rw [real_inner_comm (screenAxis n.val i) (W b)]
    ring
  have hSwap : (∑ i : Axis, ∑ b : Axis, S i b * ⟪W b,screenAxis n.val i⟫_ℝ) =
      ∑ i : Axis, ∑ b : Axis, S i b * ⟪W i,screenAxis n.val b⟫_ℝ := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ => ?_
    have h : S b i = S i b := congrFun (congrFun hS i) b
    rw [h]
  calc
    _ = r^2 * dot3 (P*B*P) S +
        r * (∑ i : Axis, ∑ b : Axis, S i b * ⟪W i,screenAxis n.val b⟫_ℝ) +
        r * (∑ i : Axis, ∑ b : Axis, S i b * ⟪W b,screenAxis n.val i⟫_ℝ) := by
      unfold dot3
      simp_rw [hEq, Finset.sum_add_distrib, ← Finset.mul_sum]
    _ = _ := by
      rw [hB,hSwap]
      simp_rw [screen_inner_sum S n.val hn hSP]
      ring

/-- The actual variation trace is the free strain minus the tangential
displacement contribution, with the unchanged factor of radius. -/
theorem oddQuadrupole_variationTrace_eq_projectedScreen
    {c : Constants} {I : Band} {z : Amp} (hz : Annular z)
    {U : ℝ → Rays} (hU : Canonical.FlatCone.RaysAt c I z U)
    (H : Harmonics) (j : Fin 5) {r : ℝ} (hr : 0 < r) :
    variationTrace c H (Canonical.FlatCone.metric c z)
      (fun a => scalarPath (Canonical.FlatCone.wave c z a)) U r (oddQuadrupoleMode j) =
      r * (oddQuadrupoleFreeStrain c H j z (2 * I.center-r) r -
        4 / Real.sqrt 12 * oddQuadrupoleDisplacement c H j U r) := by
  let C := (2 : ℝ) • quadrupoleMatrix H j
  let S (x : Space3) := tensorHarmonic H (oddQuadrupoleMode j) x
  let J (x : Space3) := rayDisplacement U (x,r)
  let X (n : Angle) := oddCurl (H.atMode (oddQuadrupoleMode j)) n.val
  let ψ (b : Axis) (x : Space3) := (J x).2 b
  let F (n : Angle) := dot3 (Matrix.of (fun a b =>
    position (freeFlight (2 * I.center-r) (toEnergy c z)) (tt a b) (r • n.val))) (S n.val)
  let G (b : Axis) (n : Angle) :=
    ∑ i : Axis, S n.val i b * fderiv ℝ (ψ b) n.val (screenAxis n.val i)
  let L (b : Axis) (n : Angle) := X n b * ψ b n.val
  let : IsFiniteMeasure solid := by unfold solid; infer_instance
  have hn (n : Angle) : 0 < ‖n.val‖ := by rw [mem_sphere_zero_iff_norm.mp n.property]; norm_num
  have hJ (x : Space3) (hx : x ≠ 0) : ContDiffAt ℝ 1 J x :=
    matchedSky_displacement_contDiffAt hU (norm_pos_iff.mpr hx) hr
  have hψ (b : Axis) (x : Space3) (hx : x ≠ 0) : ContDiffAt ℝ 1 (ψ b) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) b).contDiff.contDiffAt.comp x (hJ x hx).snd
  have hPart (n : Angle) (i b : Axis) :
      fderiv ℝ (ψ b) n.val (screenAxis n.val i) =
        (fderiv ℝ J n.val (screenAxis n.val i)).2 b := by
    let A : Four →L[ℝ] ℝ :=
      (EuclideanSpace.proj (𝕜 := ℝ) b).comp (ContinuousLinearMap.snd ℝ ℝ Space3)
    have hD := A.hasFDerivAt.comp n.val
      ((hJ n.val (norm_pos_iff.mp (hn n))).differentiableAt one_ne_zero).hasFDerivAt
    exact congrArg (fun M : Space3 →L[ℝ] ℝ => M (screenAxis n.val i)) hD.fderiv
  have hS (i b : Axis) : Continuous (fun n : Angle => S n.val i b) := by
    apply Continuous.congr
      (f := fun n : Angle => (Real.sqrt 12)⁻¹ * oddScreenPolynomial C n.val i b)
      (continuous_const.mul ((oddScreenPolynomial_smooth C i b 0).continuous.comp continuous_subtype_val))
    intro n
    rw [show S n.val = _ from oddScreenPolynomial_eq H j (mem_sphere_zero_iff_norm.mp n.property),
      Matrix.smul_apply, smul_eq_mul]
  have hAxis (i : Axis) : Continuous (fun x : Space3 => screenAxis x i) := by
    unfold screenAxis
    exact continuous_const.sub (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous).smul continuous_id)
  have hG (b : Axis) : Continuous (G b) := by
    apply continuous_finsetSum
    intro i _
    apply (hS i b).mul
    apply continuous_iff_continuousAt.mpr
    intro n
    exact (((hψ b n.val (norm_pos_iff.mp (hn n))).continuousAt_fderiv one_ne_zero).comp
      continuous_subtype_val.continuousAt).clm_apply ((hAxis i).comp continuous_subtype_val).continuousAt
  have hL (b : Axis) : Continuous (L b) := by
    apply Continuous.mul
    · apply Continuous.congr (f := fun n : Angle => oddVectorPolynomial C n.val b)
        ((oddVectorPolynomial_smooth C b 0).continuous.comp continuous_subtype_val)
      intro n
      exact congrFun (oddVectorPolynomial_eq H j n.val) b
    · exact continuous_iff_continuousAt.mpr fun n =>
        (hψ b n.val (norm_pos_iff.mp (hn n))).continuousAt.comp continuous_subtype_val.continuousAt
  have hF : Continuous F := by
    unfold F dot3
    exact continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
      ((freePositionTT_smooth c hz (2*I.center-r) a b).continuous.comp
        ((continuous_const_smul r).comp continuous_subtype_val)).mul (hS a b)
  have hGi (b : Axis) : Integrable (G b) solid :=
    (hG b).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hLi (b : Axis) : Integrable (L b) solid :=
    (hL b).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hFi : Integrable F solid :=
    hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hGreen :
      (∫ n : Angle, ∑ b : Axis, G b n ∂solid) =
        (-2 / Real.sqrt 12) * ∫ n : Angle, ⟪X n,(J n.val).2⟫_ℝ ∂solid := by
    have he (n : Angle) : ⟪X n,(J n.val).2⟫_ℝ = ∑ b : Axis, L b n := by
      simp only [EuclideanSpace.inner_eq_star_dotProduct,star_trivial,dotProduct,L,ψ]
      exact Finset.sum_congr rfl fun b _ => mul_comm _ _
    rw [integral_finsetSum _ (fun b _ => hGi b), integral_congr_ae (ae_of_all _ he),
      integral_finsetSum _ (fun b _ => hLi b), Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => oddQuadrupole_screenGreen H j b (hψ b)
  have hEq (n : Angle) :
      (r^2)⁻¹ * dot3 (screenVariation c I z U n.val r) (S n.val) =
      c.kappa * F n + (2 / r) * ∑ b : Axis, G b n := by
    have he := screenVariation_contract c I z U H j n r
    change dot3 (screenVariation c I z U n.val r) (S n.val) =
      r^2 * dot3 (Matrix.of (freeMetricEntry c z (2 * I.center-r,r • n.val))) (S n.val) +
      2 * r * ∑ i : Axis, ∑ b : Axis, S n.val i b *
        (fderiv ℝ J n.val (screenAxis n.val i)).2 b at he
    have hSum : (∑ i : Axis, ∑ b : Axis, S n.val i b *
        (fderiv ℝ J n.val (screenAxis n.val i)).2 b) = ∑ b : Axis, G b n := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun i _ =>
        congrArg (fun y : ℝ => S n.val i b * y) (hPart n i b).symm
    have hScale : dot3 (Matrix.of (freeMetricEntry c z (2 * I.center-r,r • n.val))) (S n.val) =
        c.kappa * F n := by
      simp only [F,freeMetricEntry,dot3,Matrix.of_apply,mul_assoc,Finset.mul_sum]
    rw [he, hSum, hScale]
    change (r^2)⁻¹ * (r^2 * (c.kappa * F n) + 2*r*∑ b : Axis, G b n) = _
    field_simp [hr.ne']
  rw [oddQuadrupole_variationTrace_eq_screenVariation hz hU H j hr,
    integral_congr_ae (ae_of_all _ hEq),
    integral_add (hFi.const_mul _) ((integrable_finsetSum _ fun b _ => hGi b).const_mul _),
    integral_const_mul, integral_const_mul, hGreen]
  change r / c.kappa * (c.kappa * _ + 2 / r * ((-2 / Real.sqrt 12) *
    ∫ n : Angle, ⟪X n,(J n.val).2⟫_ℝ ∂solid)) =
    r * (_ - 4 / Real.sqrt 12 *
      ((∫ n : Angle, ⟪X n,(J n.val).2⟫_ℝ ∂solid) / (c.kappa*r)))
  have hStrain : (∫ n : Angle, F n ∂solid) =
      oddQuadrupoleFreeStrain c H j z (2 * I.center-r) r := rfl
  rw [hStrain]
  field_simp [(kappa_pos c).ne', hr.ne', Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 12)]
  ring

end QG.Scalar.Laboratory
