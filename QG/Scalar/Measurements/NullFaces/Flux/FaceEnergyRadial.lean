import QG.Scalar.Measurements.NullFaces.Flux.FaceAffine
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! Smoothness of the radial chart data on the physical annulus. -/

noncomputable section

open Set QG.ScalarModel QG.ScalarModel.Null QG.Canonical.Null
open scoped ContDiff Topology

namespace QG.Scalar.Laboratory

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x} {b : ℝ} {z : Label}

private theorem radialInPatch (D : Diamond e b z) :
    MapsTo (fun r : ℝ => ((0 : ℝ),r)) (Ioo 0 D.rim) D.patch :=
  fun _ h => D.chart.2.1 ⟨h.1,h.2.le⟩

private theorem faceRadialClock_smooth (D : Diamond e b z) :
    ContDiffOn ℝ ∞ (fun r => D.k (0,r)) (Ioo 0 D.rim) := by
  have hk : ContDiffOn ℝ ∞ D.k D.patch := contDiffOn_infty.mpr fun n => (D.chart.2.2.1 n).2.1
  exact hk.comp ((contDiff_const.prodMk contDiff_id).contDiffOn) (radialInPatch D)

private theorem faceRadialV_smooth (D : Diamond e b z) :
    ContDiffOn ℝ ∞ (fun r => D.V (0,r)) (Ioo 0 D.rim) := by
  rw [contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioo]
  constructor
  · intro r hr
    exact (faceRadial_derivatives D hr).2.2.2.differentiableWithinAt
  · exact (faceRadialClock_smooth D).congr fun r hr =>
      (D.chart.2.2.2 (0,r) (radialInPatch D hr)).2.2.1

/-- The inverse time coordinate is smooth on the interior of the face. -/
theorem faceAffineInverse_smooth (D : Diamond e b z) :
    ContDiffOn ℝ ∞ (Function.invFunOn D.affine (Icc 0 D.rim)) (Ioo 0 D.B) := by
  let R := Function.invFunOn D.affine (Icc 0 D.rim)
  have hd {t : ℝ} (ht : t ∈ Ioo 0 D.B) := faceAffineInverse_hasDerivAt D ht
  have hm : MapsTo R (Ioo 0 D.B) (Ioo 0 D.rim) :=
    fun _ ht => faceAffineInverse_mem D ht
  have hne (t : ℝ) (ht : t ∈ Ioo 0 D.B) : D.k (0,R t) ≠ 0 :=
    (D.chart.2.2.2 (0,R t) (radialInPatch D (hm ht))).1.ne'
  apply contDiffOn_infty.mpr
  intro m
  induction m with
  | zero =>
    rw [Nat.cast_zero, contDiffOn_zero]
    exact (faceAffineInverse_continuousOn D).mono Ioo_subset_Icc_self
  | succ m ih =>
    rw [Nat.cast_succ, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
    refine ⟨fun t ht => (hd ht).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    have hk := ((contDiffOn_infty.mp (faceRadialClock_smooth D) m).comp ih hm).inv hne
    exact hk.congr (fun _ ht => (hd ht).deriv)

private theorem facePhiRadialJet (D : Diamond e b z) {r : ℝ} (hr : r ∈ Ioo 0 D.rim) :
    φr D r = fderiv ℝ D.φ (0,r) (0,1) ∧ φu D r = fderiv ℝ D.φ (0,r) (1,0) := by
  have hp := radialInPatch D hr
  have hg := ContDiffAt.differentiableAt
    ((D.chart.2.2.1 2).2.2.contDiffAt (D.chart.1.mem_nhds hp)) (by norm_num)
  constructor
  · have hA : HasFDerivAt (fun u : ℝ => ((0 : ℝ),u))
        ((0 : ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ ℝ)) r :=
      (hasFDerivAt_const 0 r).prodMk (hasFDerivAt_id r)
    exact congrArg (fun T : ℝ →L[ℝ] ℝ => T 1) (hg.hasFDerivAt.comp r hA).fderiv
  · have hA : HasFDerivAt (fun u : ℝ => (u,r))
        ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] ℝ)) 0 :=
      (hasFDerivAt_id 0).prodMk (hasFDerivAt_const r 0)
    exact congrArg (fun T : ℝ →L[ℝ] ℝ => T 1) (hg.hasFDerivAt.comp 0 hA).fderiv

/-- The chart data entering the determinant polynomial are smooth on the
actual interior annulus. -/
theorem faceRadialData_smooth (D : Diamond e b z) :
    ContDiffOn ℝ ∞ (φr D) (Ioo 0 D.rim) ∧
    ContDiffOn ℝ ∞ (φu D) (Ioo 0 D.rim) ∧
    ContDiffOn ℝ ∞ (fun r => D.k (0,r)) (Ioo 0 D.rim) ∧
    ContDiffOn ℝ ∞ (fun r => D.V (0,r)) (Ioo 0 D.rim) := by
  have hφ : ContDiffOn ℝ ∞ D.φ D.patch :=
    contDiffOn_infty.mpr fun n => (D.chart.2.2.1 n).2.2
  have hfd := (contDiffOn_infty_iff_fderiv_of_isOpen D.chart.1).mp hφ |>.2
  have hj (v : ℝ × ℝ) : ContDiffOn ℝ ∞ (fun r => fderiv ℝ D.φ (0,r) v) (Ioo 0 D.rim) :=
    (hfd.comp (contDiff_const.prodMk contDiff_id).contDiffOn (radialInPatch D)).clm_apply
      contDiffOn_const
  exact ⟨(hj (0,1)).congr (fun _ hr => (facePhiRadialJet D hr).1),
    (hj (1,0)).congr (fun _ hr => (facePhiRadialJet D hr).2),
    faceRadialClock_smooth D, faceRadialV_smooth D⟩

end QG.Scalar.Laboratory
