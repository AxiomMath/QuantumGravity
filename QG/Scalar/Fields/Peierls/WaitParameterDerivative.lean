import QG.ScalarModel.Spacetime
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! Commutation of the variation with a coordinate derivative on a smooth family. -/

noncomputable section

open Filter
open scoped ContDiff Topology

namespace QG.Scalar.Fields

open ScalarModel

private theorem parameter_slice_derivative {F : ℝ × Four → ℝ} {t : ℝ} {p : Four}
    (hF : DifferentiableAt ℝ F (t, p)) :
    HasDerivAt (fun r => F (r, p)) (fderiv ℝ F (t, p) (1, 0)) t :=
  hF.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id' t).prodMk (hasDerivAt_const t p))

theorem coordinate_slice_derivative {F : ℝ × Four → ℝ} {t : ℝ} {p : Four}
    (hF : DifferentiableAt ℝ F (t, p)) (i : Index) :
    d4 (fun q => F (t, q)) i p = fderiv ℝ F (t, p) (0, unit4 i) := by
  let L := (0 : Four →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Four)
  have hv : HasFDerivAt (fun q : Four => (t, q)) L p :=
    (hasFDerivAt_const t p).prodMk (hasFDerivAt_id p)
  exact congrArg (fun A : Four →L[ℝ] ℝ => A (unit4 i)) (hF.hasFDerivAt.comp p hv).fderiv

/-- A smooth parameter variation of a local field commutes with each coordinate derivative. -/
theorem hasDerivAt_d4_of_family {F : ℝ × Four → ℝ} {V : Function4} {p : Four}
    (hF : ContDiffAt ℝ 2 F (0, p))
    (hV : ∀ᶠ q in 𝓝 p, HasDerivAt (fun t => F (t, q)) (V q) 0) (i : Index) :
    HasDerivAt (fun t => d4 (fun q => F (t, q)) i p) (d4 V i p) 0 := by
  let X : ℝ × Four := (0, unit4 i)
  let T : ℝ × Four := (1, 0)
  let D := fderiv ℝ (fderiv ℝ F) (0, p)
  have hn := hF.eventually (by simp)
  have hT : Tendsto (fun t : ℝ => (t, p)) (𝓝 0) (𝓝 ((0 : ℝ), p)) :=
    (continuous_id.prodMk continuous_const).continuousAt
  have hX : Tendsto (fun q : Four => ((0 : ℝ), q)) (𝓝 p) (𝓝 ((0 : ℝ), p)) :=
    (continuous_const.prodMk continuous_id).continuousAt
  have hparam : (fun t => d4 (fun q => F (t, q)) i p) =ᶠ[𝓝 0]
      fun t => fderiv ℝ F (t, p) X := by
    filter_upwards [hT.eventually hn] with t ht using
      coordinate_slice_derivative (ht.differentiableAt (by simp)) i
  have hcoord : V =ᶠ[𝓝 p] fun q => fderiv ℝ F (0, q) T := by
    filter_upwards [hX.eventually hn, hV] with q hq hVq using
      hVq.unique (parameter_slice_derivative (hq.differentiableAt (by simp)))
  have hd : HasFDerivAt (fderiv ℝ F) D (0,p) :=
    ((hF.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have h (v : ℝ × Four) : HasFDerivAt (fun z => fderiv ℝ F z v)
      ((ContinuousLinearMap.apply ℝ ℝ v).comp D) (0,p) :=
    (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp (0,p) hd
  have hx' : HasDerivAt (fun t => fderiv ℝ F (t,p) X) (D T X) 0 := by
    simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply, T]
      using (h X).comp_hasDerivAt 0
        ((hasDerivAt_id' (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) p))
  have hp' : d4 (fun q => fderiv ℝ F (0,q) T) i p = D X T :=
    coordinate_slice_derivative (h T).differentiableAt i |>.trans (by rw [(h T).fderiv]; rfl)
  have hswap : D X T = D T X := hF.isSymmSndFDerivAt (by norm_num) X T
  have htarget : d4 V i p = D T X := by
    exact (congrArg (fun L : Four →L[ℝ] ℝ => L (unit4 i)) hcoord.fderiv_eq).trans
      (hp'.trans hswap)
  rw [htarget]
  exact hx'.congr_of_eventuallyEq hparam

end QG.Scalar.Fields
