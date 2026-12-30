import QG.Scalar.Measurements.NullFaces.Flux.SeedOddEnergyGeometry
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! The opposite quotient derivatives cancel the second jet of the tensor read. -/

noncomputable section

open Filter Set QG.ScalarModel
open QG.ScalarModel.Null (QuotientPoint)
open scoped ContDiff Topology

namespace QG.Scalar.Laboratory

set_option autoImplicit false
set_option maxHeartbeats 1300000

private theorem oddEnergy_mixedPartials {U : QuotientPoint → ℝ} {r : ℝ}
    (hU : ContDiffAt ℝ 2 U (0,r)) :
    ∃ d : ℝ,
      HasDerivAt (fun s => fderiv ℝ U (0,s) (1,0)) d r ∧
      HasDerivAt (fun s => fderiv ℝ U (s,r) (0,1)) d 0 := by
  have hd : DifferentiableAt ℝ (fderiv ℝ U) (0,r) :=
    (hU.fderiv_right (m := 1) (by norm_num)).differentiableAt_one
  have h₀ := hd.hasFDerivAt.clm_apply (hasFDerivAt_const (1,0) (0,r))
  have h₁ := hd.hasFDerivAt.clm_apply (hasFDerivAt_const (0,1) (0,r))
  have hr := h₀.comp_hasDerivAt r ((hasDerivAt_const r (0 : ℝ)).prodMk (hasDerivAt_id' r))
  have hu := h₁.comp_hasDerivAt 0 ((hasDerivAt_id' (0 : ℝ)).prodMk (hasDerivAt_const 0 r))
  have hs := (hU.isSymmSndFDerivAt (by simp)).eq (0,1) (1,0)
  refine ⟨fderiv ℝ (fderiv ℝ U) (0,r) (0,1) (1,0), ?_, ?_⟩
  · simpa [Function.comp_def] using hr
  · simpa [Function.comp_def,hs] using hu

/-- Removing the apparent singular factors in the mixed rows exposes the exact radial numerator.
The two derivatives of the angular tensor term cancel on the same quotient germ. -/
theorem seedOddEnergy_quotient_curl {r a : ℝ} (hr : 0 < r)
    {F G U : QuotientPoint → ℝ} (hF : ContDiffAt ℝ 1 F (0,r))
    (hG : ContDiffAt ℝ 1 G (0,r)) (hU : ContDiffAt ℝ 2 U (0,r)) :
    let P (s : ℝ) := F (0,s) / a / s^2 - fderiv ℝ U (0,s) (1,0)
    let Q (u : ℝ) := G (u,r) / a / r^2 - fderiv ℝ U (u,r) (0,1)
    r^3 * (deriv P r - deriv Q 0) =
      (r * fderiv ℝ F (0,r) (0,1) - 2*F (0,r) - r*fderiv ℝ G (0,r) (1,0))/a := by
  intro P Q
  obtain ⟨d,hMr,hMu⟩ := oddEnergy_mixedPartials hU
  have hFr := hF.differentiableAt_one.hasFDerivAt.comp_hasDerivAt r
    ((hasDerivAt_const r (0 : ℝ)).prodMk (hasDerivAt_id' r))
  have hGu := hG.differentiableAt_one.hasFDerivAt.comp_hasDerivAt 0
    ((hasDerivAt_id' (0 : ℝ)).prodMk (hasDerivAt_const 0 r))
  have hP : HasDerivAt P
      (((fderiv ℝ F (0,r) (0,1) / a) * r^2 - F (0,r)/a * (2*r))/(r^2)^2-d) r := by
    have h := ((hFr.div_const a).fun_div ((hasDerivAt_id' r).fun_pow 2) (pow_ne_zero 2 hr.ne')).fun_sub hMr
    simpa [P] using h
  have hQ : HasDerivAt Q (fderiv ℝ G (0,r) (1,0)/a/r^2-d) 0 :=
    ((hGu.div_const a).div_const (r^2)).fun_sub hMu
  rw [hP.deriv,hQ.deriv]
  simp only [div_eq_mul_inv]
  field_simp [hr.ne']
  ring

end QG.Scalar.Laboratory
