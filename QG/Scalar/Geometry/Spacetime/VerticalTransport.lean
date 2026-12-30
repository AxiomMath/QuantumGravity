import QG.Scalar.Geometry.Spacetime.IsometryConnection
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! Connection transport along an in-patch vertical line. -/

noncomputable section
open Set Matrix
open scoped ContDiff Matrix.Norms.Frobenius

namespace QG.Scalar.Geometry
open QG.ScalarModel QG.Canonical.CommonDevelopment Gauge

private theorem vertical_hasDerivAt (r : Space3) (s : ℝ) :
    HasDerivAt (fun t : ℝ => (t,r)) (unit4 0) s :=
  (hasDerivAt_id s).prodMk (hasDerivAt_const s r)

/-- The image velocity of an open isometry on a vertical line. -/
theorem OpenComparison.image_vertical_hasDerivAt {A B : Wait} (F : OpenComparison A B)
    {r : Space3} {s : ℝ} (hs : (s,r) ∈ F.source) :
    HasDerivAt (fun t => F.toFun (t,r))
      (fderiv ℝ F.toFun (s,r) (unit4 0)) s := by
  have hf := ((F.smooth 1).1.contDiffAt (F.source_open.mem_nhds hs)).differentiableAt one_ne_zero
  exact hf.hasFDerivAt.comp_hasDerivAt s (vertical_hasDerivAt r s)

private def entry (a b : Index) : Tensor →L[ℝ] ℝ :=
  ({ toFun := fun M => M a b
     map_add' := fun _ _ => rfl
     map_smul' := fun _ _ => rfl } : Tensor →ₗ[ℝ] ℝ).toContinuousLinearMap

private theorem jacobian_contDiffAt {f : Four → Four} {p : Four}
    (hf : ContDiffAt ℝ 2 f p) : ContDiffAt ℝ 1 (jacobian f) p := by
  apply ADM.contDiffAt_metric_iff.mpr
  intro a b
  have hc : ContDiffAt ℝ 1 (fderiv ℝ f) p := hf.fderiv_right (by norm_num)
  have he : ContDiffAt ℝ 1 (fun q => coordinate a (fderiv ℝ f q (unit4 b))) p :=
    (coordinate a).contDiff.contDiffAt.comp _ (hc.clm_apply contDiffAt_const)
  simpa only [coordinate_apply, jacobian, matrixOf_apply] using he

/-- The Jacobian of an open comparison is continuous on its source. -/
theorem OpenComparison.jacobian_continuousAt {A B : Wait} (F : OpenComparison A B)
    {p : Four} (hp : p ∈ F.source) : ContinuousAt (jacobian F.toFun) p :=
  (jacobian_contDiffAt ((F.smooth 2).1.contDiffAt (F.source_open.mem_nhds hp))).continuousAt

private theorem matrixD_eq_fderiv {f : Metric4} {p : Four}
    (hf : DifferentiableAt ℝ f p) (i : Index) :
    matrixD f i p = fderiv ℝ f p (unit4 i) := by
  ext a b
  have h := (entry a b).hasFDerivAt.comp p hf.hasFDerivAt
  exact congrArg (fun L : Four →L[ℝ] ℝ => L (unit4 i)) h.fderiv

set_option backward.isDefEq.respectTransparency false in
/-- The Jacobian evolves by the difference of the two connection actions. -/
theorem OpenComparison.jacobian_vertical_hasDerivAt {A B : Wait} (F : OpenComparison A B)
    (hA : ∀ p ∈ F.source, (A.metric p).det ≠ 0)
    (hB : ∀ q ∈ F.target, (B.metric q).det ≠ 0)
    (hBs : ∀ q ∈ F.target, (B.metric q)ᵀ = B.metric q)
    (hBg : ∀ i j, ContDiffOn ℝ 1 (fun q => B.metric q i j) F.target)
    {r : Space3} {s : ℝ} (hs : (s,r) ∈ F.source) :
    HasDerivAt (fun t => jacobian F.toFun (t,r))
      (jacobian F.toFun (s,r) * gamma A.metric 0 (s,r) -
        (∑ i, at4 (fderiv ℝ F.toFun (s,r) (unit4 0)) i • gamma B.metric i (F.toFun (s,r))) *
          jacobian F.toFun (s,r)) s := by
  have hJ := (jacobian_contDiffAt ((F.smooth 2).1.contDiffAt
    (F.source_open.mem_nhds hs))).differentiableAt one_ne_zero
  have hΓ := F.connection_at hA hB hBs hBg hs 0
  have hEq : fderiv ℝ (jacobian F.toFun) (s,r) (unit4 0) =
      jacobian F.toFun (s,r) * gamma A.metric 0 (s,r) -
      pullGamma F.toFun B.metric 0 (s,r) * jacobian F.toFun (s,r) := by
    rw [← matrixD_eq_fderiv hJ, hΓ, add_sub_cancel_right]
  have hd := hJ.hasFDerivAt.comp_hasDerivAt s (vertical_hasDerivAt r s)
  change HasDerivAt (fun t => jacobian F.toFun (t,r))
    (fderiv ℝ (jacobian F.toFun) (s,r) (unit4 0)) s at hd
  change HasDerivAt (fun t => jacobian F.toFun (t,r))
    (jacobian F.toFun (s,r) * gamma A.metric 0 (s,r) -
      pullGamma F.toFun B.metric 0 (s,r) * jacobian F.toFun (s,r)) s
  exact hEq ▸ hd

end QG.Scalar.Geometry
