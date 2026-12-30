import QG.Scalar.Measurements.Stations.QuantumFields.StationFlatScreenDifference

/-! Tensor harmonics remove the round part of the displacement difference. -/

noncomputable section
open Filter MeasureTheory Set Matrix QG.ScalarModel QG.ScalarModel.Null
open QG.Canonical.Null (Diamond Bondi polarGauge tangentBlock)
open QG.Scalar.Geometry.Dirichlet (StationaryEnergy)
open scoped Topology ContDiff InnerProductSpace

namespace QG.Scalar.Laboratory

open private stationFlatScreen_chart stationFlatScreen_moved_pair
  from QG.Scalar.Measurements.Stations.QuantumFields.StationFlatScreenBase
open private stationFlatScreenPoint stationFlatScreenDifference stationFlatScreenDifference_angular
  from QG.Scalar.Measurements.Stations.QuantumFields.StationFlatScreenDifference
open private stationFlatScreen_angular_round from QG.Scalar.Measurements.Stations.QuantumFields.StationFlatScreenTransport
open private screenAxis screenVariation freeVariationTensor from QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleScreenVariation
open private rayDisplacement rayDisplacement_contDiffAt from QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleDisplacement
open private tangent_axis_inner from QG.Scalar.Measurements.Area.VacuumArea
open private tensorHarmonic_screen_properties tensorHarmonic_matchedScreen_pointwise
  continuous_tensorHarmonic_on_sphere from QG.Scalar.Measurements.Area.Traces.TensorTrace
open private freeMetricEntry from QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleMetricRegular

set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {b τ : ℝ} {χ : Test} {θ : ℝ} {z : Amp} {I : Band} {U : ℝ → Rays}

private def stationFlatScreenAngular (Z : Space3 × ℝ → Four) (r : ℝ) (n : Space3) (i : Axis) : Space3 :=
  fderiv ℝ (fun m => r⁻¹ • (Z (m,r)).2) n (screenAxis n i)

private def stationFlatScreenBlock (Z : Space3 × ℝ → Four) (r : ℝ) (n : Space3) : Mat3 :=
  Matrix.of fun i j => ⟪stationFlatScreenAngular Z r n i,screenAxis n j⟫_ℝ +
    ⟪screenAxis n i,stationFlatScreenAngular Z r n j⟫_ℝ

private theorem stationFlatScreenAngular_eq {Z : Space3 × ℝ → Four} {n : Space3} {r : ℝ}
    (hd : DifferentiableAt ℝ (fun m => Z (m,r)) n) (i : Axis) :
    stationFlatScreenAngular Z r n i = r⁻¹ • (fderiv ℝ (fun m => Z (m,r)) n (screenAxis n i)).2 := by
  have h := (ContinuousLinearMap.snd ℝ ℝ Space3).hasFDerivAt.comp n hd.hasFDerivAt
  have h' : HasFDerivAt (fun m => r⁻¹ • (Z (m,r)).2) _ n := h.const_smul r⁻¹
  rw [stationFlatScreenAngular, h'.fderiv]
  rfl

private theorem stationFlatScreenBlock_round {Z : Space3 × ℝ → Four} {b r : ℝ}
    (hA : ∀ n : Space3, ‖n‖ = 1 → ∀ r ∈ Ioc 0 b, DifferentiableAt ℝ (fun m => Z (m,r)) n)
    (hRatio : ∀ n : Space3, ‖n‖ = 1 → ∀ r ∈ Ioc 0 b, ∀ i : Axis,
      ⟪screenAxis n i,(Z (n,r)).2⟫_ℝ / r = ⟪screenAxis n i,(Z (n,b)).2⟫_ℝ / b)
    (H : Harmonics) (j : ModeIndex) (n : Angle) (hr : r ∈ Ioc 0 b) :
    dot3 (stationFlatScreenBlock Z r n.val) (tensorHarmonic H j n.val) =
      dot3 (stationFlatScreenBlock Z b n.val) (tensorHarmonic H j n.val) := by
  let W (m : Space3) := r⁻¹ • (Z (m,r)).2 - b⁻¹ • (Z (m,b)).2
  have hb : b ∈ Ioc 0 b := ⟨hr.1.trans_le hr.2,le_rfl⟩
  have hn := mem_sphere_zero_iff_norm.mp n.property
  have hA' (s : ℝ) (hs : s ∈ Ioc 0 b) : DifferentiableAt ℝ (fun m => s⁻¹ • (Z (m,s)).2) n.val := by
    change DifferentiableAt ℝ (s⁻¹ • fun m => (Z (m,s)).2) n.val
    exact (hA n.val hn s hs).snd.const_smul s⁻¹
  have hd : DifferentiableAt ℝ W n.val := (hA' r hr).sub (hA' b hb)
  have hN (m : Space3) (hm : ‖m‖ = 1) (i : Axis) :
      ⟪screenAxis m i,W m⟫_ℝ = 0 := by
    simpa [W,inner_sub_right,real_inner_smul_right,div_eq_inv_mul,sub_eq_zero] using hRatio m hm r hr i
  have hW (i : Axis) : fderiv ℝ W n.val (screenAxis n.val i) =
      stationFlatScreenAngular Z r n.val i - stationFlatScreenAngular Z b n.val i := by
    erw [fderiv_sub (hA' r hr) (hA' b hb)]
    rfl
  have hMat : stationFlatScreenBlock Z r n.val - stationFlatScreenBlock Z b n.val =
      (2 * ⟪n.val,W n.val⟫_ℝ) • Project n.val := by
    ext i k
    have h₁ := stationFlatScreen_angular_round hn hd hN i k
    have h₂ := stationFlatScreen_angular_round hn hd hN k i
    rw [hW,inner_sub_left] at h₁ h₂
    rw [real_inner_comm (screenAxis n.val i) (stationFlatScreenAngular Z r n.val k),
      real_inner_comm (screenAxis n.val i) (stationFlatScreenAngular Z b n.val k),
      real_inner_comm (screenAxis n.val i) (screenAxis n.val k)] at h₂
    simp only [stationFlatScreenBlock,Matrix.sub_apply,of_apply,Matrix.smul_apply,smul_eq_mul]
    rw [← tangent_axis_inner n.val hn i k]
    change _ = 2 * ⟪n.val,W n.val⟫_ℝ * ⟪screenAxis n.val i,screenAxis n.val k⟫_ℝ
    linarith only [h₁,h₂]
  have he := congrArg (fun T => dot3 T (tensorHarmonic H j n.val)) hMat
  rw [QG.Geometry.dot3_sub_left,QG.Geometry.dot3_scale,
    (tensorHarmonic_screen_properties H j hn).2.2.2,mul_zero] at he
  exact sub_eq_zero.mp he

private theorem stationFlatScreenBlock_difference
    (P : SeedDiamondRawInputs e 0 τ b) (hχ : Completion χ) (hz : Seed c χ (0,θ) 0)
    (B : StationaryEnergy c) (hB : e.lift = B.lift) (w : Label) (hw : amplitude c.hbar w =ᵐ[volume] z)
    (hI : 2 * I.center = b) (hU : Canonical.FlatCone.RaysAt c I z U)
    {ξ : Four → Four} {q₀ : Four} (n : Angle) {r : ℝ} (hr : r ∈ Ioc 0 b) :
    let D := P.realize hχ hz
    let v := movePoints D.g D.field (faceWardVariation D w) ξ
    DifferentiableAt ℝ ξ (stationFlatScreenPoint b (n.val,r)) →
    (r ^ 2)⁻¹ • (QG.Canonical.Null.tangentBlock D v.1 (0,r) n.val - screenVariation c I z U n.val r) =
      stationFlatScreenBlock (stationFlatScreenDifference b U ξ q₀) r n.val := by
  intro D v hξ
  have hn := mem_sphere_zero_iff_norm.mp n.property
  have hn' : 0 < ‖n.val‖ := by rw [hn]; exact zero_lt_one
  have hA (i : Axis) := stationFlatScreenDifference_angular (q₀ := q₀) hn' hr.1 hU hξ (screenAxis n.val i)
  obtain ⟨hpatch,hchart⟩ := stationFlatScreen_chart P hχ hz r hr
  obtain ⟨hp,_,hX⟩ := hchart n.val
  ext i j
  simp only [Matrix.smul_apply,Matrix.sub_apply,smul_eq_mul]
  rw [show QG.Canonical.Null.tangentBlock D v.1 (0,r) n.val i j = metricPair (v.1 (radialMap D.q (0,r) n.val))
      (polarFrame D.q (0,r) n.val 0 (axis i)) (polarFrame D.q (0,r) n.val 0 (axis j)) from rfl]
  rw [hp,hX,hX]
  erw [stationFlatScreen_moved_pair B hB D w hw hξ]
  rw [stationFlatScreenBlock,
    Matrix.of_apply,stationFlatScreenAngular_eq (hA i).1.differentiableAt,
    stationFlatScreenAngular_eq (hA j).1.differentiableAt,(hA i).2,(hA j).2]
  simp only [screenVariation, Matrix.of_apply, hI, minkowski, Prod.smul_mk, smul_zero,
    mul_zero, zero_add, neg_zero, zero_mul, Prod.snd_sub, inner_sub_left, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right, screenAxis,stationFlatScreenPoint,rayDisplacement]
  field_simp [hr.1.ne']; ring

private theorem stationFlatScreenBlock_continuous {Z : Space3 × ℝ → Four} {r : ℝ}
    (hZ : ∀ n : Angle, ContDiffAt ℝ 1 (fun m => Z (m,r)) n.val) :
    Continuous (fun n : Angle => stationFlatScreenBlock Z r n.val) := by
  have hX (i : Axis) : Continuous (fun n : Angle => screenAxis n.val i) := by
    unfold screenAxis
    exact continuous_const.sub (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
      continuous_subtype_val).smul continuous_subtype_val)
  have hA (i : Axis) : Continuous (fun n : Angle => stationFlatScreenAngular Z r n.val i) := by
    rw [continuous_iff_continuousAt]
    intro n
    exact (((((hZ n).snd.const_smul r⁻¹).continuousAt_fderiv one_ne_zero).comp'
      continuous_subtype_val.continuousAt).clm_apply (hX i).continuousAt)
  apply continuous_pi fun i => continuous_pi fun j => ?_
  exact ((hA i).inner (hX j)).add ((hX i).inner (hA j))

private theorem stationFlatScreen_dot_continuous {A S : Angle → Mat3}
    (hA : Continuous A) (hS : Continuous S) : Continuous (fun n => dot3 (A n) (S n)) := by
  unfold dot3
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    ((continuous_apply j).comp ((continuous_apply i).comp hA)).mul
      ((continuous_apply j).comp ((continuous_apply i).comp hS))

private theorem stationFlatScreen_matched_dot_continuous (hz : Annular z)
    (hU : Canonical.FlatCone.RaysAt c I z U) (H : Harmonics) (j : ModeIndex) {r : ℝ} (hr : 0 < r) :
    Continuous (fun n : Angle => dot3
      (deriv (fun a => shape (Canonical.FlatCone.metric c z a) (U a) n.val r) 0)
      (tensorHarmonic H j n.val)) := by
  simp_rw [tensorHarmonic_matchedScreen_pointwise hz hU H j _ hr]
  have hQ : Continuous (fun n : Angle => (2 * I.center-r,r • n.val)) :=
    continuous_const.prodMk ((continuous_const_smul r).comp continuous_subtype_val)
  have hS := continuous_tensorHarmonic_on_sphere H j
  have hW (i l : Axis) : Continuous (fun n : Angle =>
      (fderiv ℝ (fun m => rayDisplacement U (m,r)) n.val (screenAxis n.val i)).2 l) := by
    apply (EuclideanSpace.proj (𝕜 := ℝ) l).continuous.comp
    apply Continuous.snd
    rw [continuous_iff_continuousAt]
    intro n
    have hn : 0 < ‖n.val‖ := by rw [mem_sphere_zero_iff_norm.mp n.property]; exact zero_lt_one
    have hF : ContDiffAt ℝ 1 (fun m => rayDisplacement U (m,r)) n.val :=
      (rayDisplacement_contDiffAt hU (n.val,r) hn hr).comp n.val
        (contDiff_id.prodMk contDiff_const).contDiffAt
    have hX : Continuous (fun n : Angle => screenAxis n.val i) := by
      unfold screenAxis
      exact continuous_const.sub (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
        continuous_subtype_val).smul continuous_subtype_val)
    exact ((hF.continuousAt_fderiv one_ne_zero).comp' continuous_subtype_val.continuousAt).clm_apply
      hX.continuousAt
  apply Continuous.add
  · apply stationFlatScreen_dot_continuous _ hS
    exact continuous_pi fun i => continuous_pi fun l =>
      (freeMetricEntry_contDiff c hz i l 0).continuous.comp hQ
  · apply continuous_const.mul
    exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun l _ =>
      ((continuous_apply l).comp ((continuous_apply i).comp hS)).mul (hW i l)

end QG.Scalar.Laboratory
