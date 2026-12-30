import QG.Scalar.Laboratory.Newton.Flow.NewtonLinearizedAxis

/-! The first and second joint derivatives of the linearized gradient. -/

noncomputable section

open scoped ContDiff

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Scattering Geometry.Dirichlet

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem first_joint {G : E → E} {Y V : Space3 → E}
    (hG : ContDiff ℝ ∞ G) (hY : ContDiff ℝ ∞ Y) (hV : ContDiff ℝ ∞ V)
    (b p : Space3) :
    fderiv ℝ (fun a => fderiv ℝ G (Y a) (V a)) b p =
      fderiv ℝ G (Y b) (fderiv ℝ V b p) +
        fderiv ℝ (fderiv ℝ G) (Y b) (fderiv ℝ Y b p) (V b) := by
  have hD : ContDiff ℝ ∞ (fderiv ℝ G) := hG.fderiv_right (m := ∞) (by simp)
  have hdY := (hY.differentiable (by simp) b).hasFDerivAt
  have hdV := (hV.differentiable (by simp) b).hasFDerivAt
  have hd := ((hD.differentiable (by simp) (Y b)).hasFDerivAt.comp b hdY).clm_apply hdV
  exact DFunLike.congr_fun hd.fderiv p

theorem orbit_screen_joint_one {G : E → E} {Y V : Space3 → E}
    (hG : ContDiff ℝ ∞ G) (hY : ContDiff ℝ ∞ Y) (hV : ContDiff ℝ ∞ V)
    (b p : Space3) :
    iteratedFDeriv ℝ 1 (fun a => fderiv ℝ G (Y a) (V a)) b ![p] =
      fderiv ℝ G (Y b) (iteratedFDeriv ℝ 1 V b ![p]) +
        iteratedFDeriv ℝ 2 G (Y b) ![iteratedFDeriv ℝ 1 Y b ![p], V b] := by
  simpa only [iteratedFDeriv_one_apply, iteratedFDeriv_two_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one] using first_joint hG hY hV b p

private theorem derivative_eval {F : Space3 → E} (hF : ContDiff ℝ ∞ F) (b q : Space3) :
    HasFDerivAt (fun a => fderiv ℝ F a q)
      ((fderiv ℝ (fderiv ℝ F) b).flip q) b := by
  have hD : ContDiff ℝ ∞ (fderiv ℝ F) := hF.fderiv_right (m := ∞) (by simp)
  exact (ContinuousLinearMap.apply ℝ E q).hasFDerivAt.comp b
    (hD.differentiable (by simp) b).hasFDerivAt

private theorem second_joint {G : E → E} {Y V : Space3 → E}
    (hG : ContDiff ℝ ∞ G) (hY : ContDiff ℝ ∞ Y) (hV : ContDiff ℝ ∞ V)
    (b p q : Space3) :
    fderiv ℝ (fderiv ℝ (fun a => fderiv ℝ G (Y a) (V a))) b p q =
      (fderiv ℝ G (Y b) (fderiv ℝ (fderiv ℝ V) b p q) +
        fderiv ℝ (fderiv ℝ G) (Y b) (fderiv ℝ Y b p) (fderiv ℝ V b q)) +
      (fderiv ℝ (fderiv ℝ G) (Y b) (fderiv ℝ Y b q) (fderiv ℝ V b p) +
        (fderiv ℝ (fderiv ℝ G) (Y b) (fderiv ℝ (fderiv ℝ Y) b p q) (V b) +
          fderiv ℝ (fderiv ℝ (fderiv ℝ G)) (Y b) (fderiv ℝ Y b p) (fderiv ℝ Y b q) (V b))) := by
  let H (a : Space3) := fderiv ℝ G (Y a) (V a)
  have hDiff : ContDiff ℝ ∞ (fderiv ℝ G) := hG.fderiv_right (m := ∞) (by simp)
  have hH : ContDiff ℝ ∞ H := (hDiff.comp hY).clm_apply hV
  have hHq := derivative_eval hH b q
  have hEq : (fun a => fderiv ℝ H a q) = fun a =>
      fderiv ℝ G (Y a) (fderiv ℝ V a q) +
        fderiv ℝ (fderiv ℝ G) (Y a) (fderiv ℝ Y a q) (V a) :=
    funext fun a => first_joint hG hY hV a q
  rw [hEq] at hHq
  have hDDiff : ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ G)) :=
    hDiff.fderiv_right (m := ∞) (by simp)
  have hdY := (hY.differentiable (by simp) b).hasFDerivAt
  have hdV := (hV.differentiable (by simp) b).hasFDerivAt
  have hFirst := ((hDiff.differentiable (by simp) (Y b)).hasFDerivAt.comp b hdY).clm_apply
    (derivative_eval hV b q)
  have hSecond := (((hDDiff.differentiable (by simp) (Y b)).hasFDerivAt.comp b hdY).clm_apply
    (derivative_eval hY b q)).clm_apply hdV
  exact DFunLike.congr_fun (hHq.unique (hFirst.add hSecond)) p

theorem orbit_screen_joint_two {G : E → E} {Y V : Space3 → E}
    (hG : ContDiff ℝ ∞ G) (hY : ContDiff ℝ ∞ Y) (hV : ContDiff ℝ ∞ V)
    (b p q : Space3) :
    iteratedFDeriv ℝ 2 (fun a => fderiv ℝ G (Y a) (V a)) b ![p,q] =
      (fderiv ℝ G (Y b) (iteratedFDeriv ℝ 2 V b ![p,q]) +
        iteratedFDeriv ℝ 2 G (Y b) ![iteratedFDeriv ℝ 1 Y b ![p], iteratedFDeriv ℝ 1 V b ![q]]) +
      (iteratedFDeriv ℝ 2 G (Y b) ![iteratedFDeriv ℝ 1 Y b ![q], iteratedFDeriv ℝ 1 V b ![p]] +
        (iteratedFDeriv ℝ 2 G (Y b) ![iteratedFDeriv ℝ 2 Y b ![p,q], V b] +
          iteratedFDeriv ℝ 3 G (Y b) ![iteratedFDeriv ℝ 1 Y b ![p], iteratedFDeriv ℝ 1 Y b ![q], V b])) := by
  rw [iteratedFDeriv_succ_apply_right (n := 2) (f := G), iteratedFDeriv_two_apply]
  simpa [iteratedFDeriv_two_apply, Fin.init] using second_joint hG hY hV b p q

end QG.Scalar.Dynamics.Einstein
