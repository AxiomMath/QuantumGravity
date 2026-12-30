import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterAngularScreen
import QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet

/-! The quotient wave operator commutes with a fixed angular contraction. -/

noncomputable section

open Filter Matrix QG.ScalarModel
open QG.ScalarModel.Null (QuotientPoint)
open scoped ContDiff Topology

namespace QG.Scalar.Laboratory

open private angularSliceDeriv radialSliceDeriv radialSliceDeriv_contDiffAt
  radialSliceDeriv_eq angularSliceDeriv_eq radial_angular_comm
  from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet

set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Left side of the unscaled angular equation with the radial flux subtracted. -/
def seedMasterWave (V : QuotientPoint → ℝ) (B : QuotientPoint → E) (a : QuotientPoint) : E :=
  (2*a.2) • radialSliceDeriv (angularSliceDeriv (fun q => q.2 • B q)) a -
    radialSliceDeriv (fun q => (q.2 * V q) • radialSliceDeriv B q) a

private theorem seedMasterWave_map {V : QuotientPoint → ℝ} {a : QuotientPoint}
    {B : QuotientPoint → E} (hV : ContDiffAt ℝ 1 V a) (hB : ContDiffAt ℝ 2 B a)
    (L : E →L[ℝ] ℝ) :
    seedMasterWave V (L ∘ B) a = L (seedMasterWave V B a) := by
  let Y (q : QuotientPoint) := q.2 • B q
  let F (q : QuotientPoint) := (q.2*V q) • radialSliceDeriv B q
  have hY : ContDiffAt ℝ 2 Y a := contDiffAt_snd.smul hB
  have hF : ContDiffAt ℝ 1 F a :=
    (contDiffAt_snd.mul hV).smul (radialSliceDeriv_contDiffAt (m := 1) hB)
  have hR {f : QuotientPoint → E} {q : QuotientPoint} (hf : DifferentiableAt ℝ f q) :
      radialSliceDeriv (L ∘ f) q = L (radialSliceDeriv f q) := by
    rw [radialSliceDeriv_eq (L.differentiableAt.comp q hf),radialSliceDeriv_eq hf,
      fderiv_comp q L.differentiableAt hf,L.fderiv,ContinuousLinearMap.comp_apply]
  have hG : radialSliceDeriv (L ∘ Y) =ᶠ[𝓝 a] L ∘ radialSliceDeriv Y :=
    (hY.eventually (by norm_num)).mono fun _ hq => hR (hq.differentiableAt two_ne_zero)
  have hFlux : (fun q => (q.2 * V q) • radialSliceDeriv (L ∘ B) q) =ᶠ[𝓝 a] L ∘ F := by
    filter_upwards [hB.eventually (by norm_num)] with q hq
    simp only [hR (hq.differentiableAt two_ne_zero),Function.comp_apply,F,map_smul]
  have hTime : (fun q : QuotientPoint => q.2 • (L ∘ B) q) = L ∘ Y := by
    funext q
    simp only [Y,Function.comp_apply,map_smul]
  have hD := (radialSliceDeriv_contDiffAt (m := 1) hY).differentiableAt_one
  have hu : Tendsto (fun t => (t,a.2)) (𝓝 a.1) (𝓝 a) :=
    (continuous_id.prodMk continuous_const).continuousAt
  have hr : Tendsto (fun r => (a.1,r)) (𝓝 a.2) (𝓝 a) :=
    (continuous_const.prodMk continuous_id).continuousAt
  have hU : angularSliceDeriv (radialSliceDeriv (L ∘ Y)) a =
      L (angularSliceDeriv (radialSliceDeriv Y) a) := by
    refine (hG.comp_tendsto hu).deriv_eq.trans ?_
    change angularSliceDeriv (L ∘ radialSliceDeriv Y) a = _
    rw [angularSliceDeriv_eq (L.differentiableAt.comp a hD),angularSliceDeriv_eq hD,
      fderiv_comp a L.differentiableAt hD,L.fderiv,ContinuousLinearMap.comp_apply]
  have hV' : radialSliceDeriv (fun q => (q.2 * V q) • radialSliceDeriv (L ∘ B) q) a =
      L (radialSliceDeriv F a) :=
    (hFlux.comp_tendsto hr).deriv_eq.trans (hR hF.differentiableAt_one)
  rw [seedMasterWave,seedMasterWave,hTime,radial_angular_comm (L.contDiff.contDiffAt.comp a hY),
    radial_angular_comm hY,hU,hV',map_sub,map_smul]

private def seedMasterTensorRead (T : Mat3) : (Axis → Axis → ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun B => dot3 (Matrix.of B) T
    map_add' := by
      intro B C
      simp only [dot3,of_apply,Pi.add_apply,add_mul,Finset.sum_add_distrib]
    map_smul' := by
      intro r B
      simp only [dot3,of_apply,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum,mul_assoc] }

theorem seedMasterWave_dot {V : QuotientPoint → ℝ} {a : QuotientPoint}
    {B : QuotientPoint → Mat3} (hV : ContDiffAt ℝ 1 V a)
    (hB : ∀ i j, ContDiffAt ℝ 2 (fun q => B q i j) a) (T : Mat3) :
    seedMasterWave V (fun q => dot3 (B q) T) a =
      dot3 (Matrix.of (seedMasterWave V (fun q i j => B q i j) a)) T := by
  let G (q : QuotientPoint) (i j : Axis) := B q i j
  have hG : ContDiffAt ℝ 2 G a := contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j => hB i j
  exact seedMasterWave_map hV hG (seedMasterTensorRead T)

end QG.Scalar.Laboratory
