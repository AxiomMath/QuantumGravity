import QG.Scalar.Measurements.NullFaces.Charts.FlatFaceBondiCancellation
import QG.Scalar.Integration.Charts.CurrentMarkLie

/-! Express the literal Cartesian Lie variation on a local parametrization.
The parametrization may have a redundant angular variable. -/

noncomputable section

open Filter QG.ScalarModel QG.ScalarModel.Null
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open QG.Scalar.Geometry.Gauge (coordinate coordinate_apply)
open private flatFaceMetric_expand flatFaceMetricPair_add from QG.Scalar.Measurements.NullFaces.Charts.FlatFaceBondiCancellation
open private lie_metricPair from QG.Scalar.Integration.Charts.CurrentMarkLie

set_option autoImplicit false
set_option maxHeartbeats 800000

private theorem seedBondi_pair_lie {g : Metric4} {ξ : Four → Four} {p : Four}
    (hξ : DifferentiableAt ℝ ξ p) (v w : Four) :
    metricPair (lie g ξ p) v w =
      metricPair (Matrix.of fun i j => fderiv ℝ (fun q => g q i j) p (ξ p)) v w +
      metricPair (g p) (fderiv ℝ ξ p v) w + metricPair (g p) v (fderiv ℝ ξ p w) := by
  have hL := flatFaceMetric_expand (g p) (fderiv ℝ ξ p) (ContinuousLinearMap.id ℝ Four) v w
  have hR := flatFaceMetric_expand (g p) (ContinuousLinearMap.id ℝ Four) (fderiv ℝ ξ p) v w
  simp only [ContinuousLinearMap.id_apply] at hL hR
  rw [hL,hR]
  simp only [metricPair,lie_metricPair hξ,Matrix.of_apply,add_mul,Finset.sum_add_distrib]

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem seedBondi_pair_derivative {g : E → Tensor} {v w : E → Four} {p : E}
    (hg : ∀ i j, DifferentiableAt ℝ (fun q => g q i j) p)
    (hv : DifferentiableAt ℝ v p) (hw : DifferentiableAt ℝ w p) (Z : E) :
    fderiv ℝ (fun q => metricPair (g q) (v q) (w q)) p Z =
      metricPair (Matrix.of fun i j => fderiv ℝ (fun q => g q i j) p Z) (v p) (w p) +
      metricPair (g p) (fderiv ℝ v p Z) (w p) +
      metricPair (g p) (v p) (fderiv ℝ w p Z) := by
  let V (i : Index) := coordinate i ∘ v
  let W (i : Index) := coordinate i ∘ w
  have hV (i : Index) : DifferentiableAt ℝ (V i) p :=
    (coordinate i).differentiableAt.comp p hv
  have hW (i : Index) : DifferentiableAt ℝ (W i) p :=
    (coordinate i).differentiableAt.comp p hw
  have dV (i : Index) : fderiv ℝ (V i) p Z = at4 (fderiv ℝ v p Z) i := by
    change fderiv ℝ (coordinate i ∘ v) p Z = _
    rw [fderiv_comp p (coordinate i).differentiableAt hv,
      ContinuousLinearMap.fderiv,ContinuousLinearMap.comp_apply,coordinate_apply]
  have dW (i : Index) : fderiv ℝ (W i) p Z = at4 (fderiv ℝ w p Z) i := by
    change fderiv ℝ (coordinate i ∘ w) p Z = _
    rw [fderiv_comp p (coordinate i).differentiableAt hw,
      ContinuousLinearMap.fderiv,ContinuousLinearMap.comp_apply,coordinate_apply]
  have hP (i j : Index) :
      DifferentiableAt ℝ (fun q => g q i j * V i q * W j q) p :=
    ((hg i j).mul (hV i)).mul (hW j)
  have hS (i : Index) :
      DifferentiableAt ℝ (fun q => ∑ j, g q i j * V i q * W j q) p :=
    DifferentiableAt.fun_sum fun j _ => hP i j
  have hd (i j : Index) :
      fderiv ℝ (fun q => g q i j * V i q * W j q) p Z =
      (fderiv ℝ (fun q => g q i j) p Z * V i p + g p i j * at4 (fderiv ℝ v p Z) i) *
        W j p + g p i j * V i p * at4 (fderiv ℝ w p Z) j := by
    have hmul {f k : E → ℝ} (hf : DifferentiableAt ℝ f p) (hk : DifferentiableAt ℝ k p) :
        fderiv ℝ (fun q => f q * k q) p Z =
          fderiv ℝ f p Z * k p + f p * fderiv ℝ k p Z := by
      simp [fderiv_fun_mul hf hk,mul_comm,add_comm]
    rw [hmul (f := fun q => g q i j * V i q) ((hg i j).mul (hV i)) (hW j),
      hmul (f := fun q => g q i j) (hg i j) (hV i),dV,dW]
  change fderiv ℝ (fun q => ∑ i, ∑ j, g q i j * V i q * W j q) p Z = _
  rw [fderiv_fun_sum (fun i _ => hS i),_root_.sum_apply]
  simp_rw [fderiv_fun_sum (fun j _ => hP _ j),_root_.sum_apply,hd]
  simp only [metricPair, Matrix.of_apply, add_mul, Finset.sum_add_distrib, V, W,
    Function.comp_apply, coordinate_apply]

/-- Naturality of the three Lie terms on a parametrized open patch. -/
theorem seedBondi_lie_parametrization {g : Metric4} {V : E → Four} {X : E → E}
    {ξ : Four → Four} {p : E} (hV : ContDiffAt ℝ 2 V p)
    (hX : DifferentiableAt ℝ X p) (hξ : DifferentiableAt ℝ ξ (V p))
    (hg : ∀ i j, DifferentiableAt ℝ (fun q => g q i j) (V p))
    (hEq : ξ ∘ V =ᶠ[𝓝 p] fun q => fderiv ℝ V q (X q)) (v w : E) :
    let B (q : E) (v w : E) := metricPair (g (V q)) (fderiv ℝ V q v) (fderiv ℝ V q w)
    metricPair (lie g ξ (V p)) (fderiv ℝ V p v) (fderiv ℝ V p w) =
      fderiv ℝ (fun q => B q v w) p (X p) +
      B p (fderiv ℝ X p v) w + B p v (fderiv ℝ X p w) := by
  intro B
  let L := fderiv ℝ V
  have hV₁ := hV.differentiableAt two_ne_zero
  have hL := (hV.fderiv_right (m := 1) (by norm_num)).differentiableAt_one
  have hVal : ξ (V p) = L p (X p) := hEq.eq_of_nhds
  have hD (v : E) : fderiv ℝ ξ (V p) (L p v) =
      fderiv ℝ (fun q => L q v) p (X p) + L p (fderiv ℝ X p v) := by
    have h := congrArg (fun D : E →L[ℝ] Four => D v) hEq.fderiv_eq
    rw [fderiv_comp p hξ hV₁,ContinuousLinearMap.comp_apply,
      fderiv_clm_apply hL hX,_root_.add_apply,ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply] at h
    rw [fderiv_clm_apply hL (differentiableAt_const v)]
    simp only [_root_.add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,
      fderiv_const_apply,_root_.zero_apply,map_zero,zero_add]
    rw [hV.isSymmSndFDerivAt (by norm_num) (X p) v,add_comm]
    exact h
  have hc (i j : Index) : fderiv ℝ (fun q => g (V q) i j) p (X p) =
      fderiv ℝ (fun q => g q i j) (V p) (ξ (V p)) := by
    change fderiv ℝ ((fun q => g q i j) ∘ V) p (X p) = _
    rw [fderiv_comp p (hg i j) hV₁,ContinuousLinearMap.comp_apply,← hVal]
  have hPair := seedBondi_pair_derivative (g := g ∘ V) (fun i j => (hg i j).comp p hV₁)
    (hL.clm_apply (differentiableAt_const v)) (hL.clm_apply (differentiableAt_const w)) (X p)
  simp only [Function.comp_apply] at hPair
  unfold B
  rw [seedBondi_pair_lie hξ,hPair,hD v,hD w]
  simp only [hc,metricPair,← coordinate_apply,map_add,add_mul,mul_add,Finset.sum_add_distrib]
  ring

end

end QG.Scalar.Laboratory
