import QG.ScalarModel.Oscillators
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

noncomputable section

open MeasureTheory Set
open scoped ContDiff

namespace QG.Scalar.Fields

open ScalarModel

set_option autoImplicit false

theorem flight_frame_time_parts {l : ℝ} (hl : 0 < l)
    {a : ℝ → ℂ} {T : ℝ → ℝ} {Y : ℝ → Space3} {F : ℝ × Space3 → ℂ}
    (ha : ∀ t ∈ Icc 0 l, ContDiffAt ℝ 1 a t) (ha₀ : a 0 = 0) (ha₁ : a l = 0)
    (hT : ∀ t ∈ Icc 0 l, ContDiffAt ℝ 2 T t)
    (ht : ∀ t ∈ Icc 0 l, 0 < deriv T t)
    (hY : ∀ t ∈ Icc 0 l, ContDiffAt ℝ 1 Y t)
    (hF : ∀ t ∈ Icc 0 l, ContDiffAt ℝ 1 F (T t,Y t)) :
    let d := fun s => a s / ((deriv T s : ℝ) : ℂ)
    (∫ s in (0:ℝ)..l, a s * fderiv ℝ F (T s,Y s) (1,0)) =
      -(∫ s in (0:ℝ)..l, deriv d s * F (T s,Y s)) -
       (∫ s in (0:ℝ)..l, d s * fderiv ℝ F (T s,Y s) (0, deriv Y s)) := by
  intro d
  let curve : ℝ → ℝ × Space3 := fun s => (T s, Y s)
  let g : ℝ → ℂ := fun s => F (curve s)
  let D : ℝ → (ℝ × Space3 →L[ℝ] ℂ) := fun s => fderiv ℝ F (curve s)
  let timeTerm : ℝ → ℂ := fun s => a s * D s (1, 0)
  let amplitudeTerm : ℝ → ℂ := fun s => deriv d s * g s
  let spatialTerm : ℝ → ℂ := fun s => d s * D s (0, deriv Y s)
  have ht_ne (s : ℝ) (hs : s ∈ Icc 0 l) : ((deriv T s : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ht s hs).ne'
  have hd (s : ℝ) (hs : s ∈ Icc 0 l) : ContDiffAt ℝ 1 d s := by
    have hT' : ContDiffAt ℝ 1 (deriv T) s := (hT s hs).derivWithin (by decide)
    have hden : ContDiffAt ℝ 1 (fun x => ((deriv T x : ℝ) : ℂ)) s :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp s hT'
    simpa only [d, div_eq_mul_inv] using (ha s hs).mul (hden.fun_inv (ht_ne s hs))
  have hcurve (s : ℝ) (hs : s ∈ Icc 0 l) : ContDiffAt ℝ 1 curve s :=
    ((hT s hs).of_le (by decide)).prodMk (hY s hs)
  have hproduct (s : ℝ) (hs : s ∈ Icc 0 l) :
      HasDerivAt (fun x => d x * g x) (amplitudeTerm s + (timeTerm s + spatialTerm s)) s := by
    have hcurveDeriv : HasDerivAt curve (deriv T s, deriv Y s) s :=
      ((hT s hs).differentiableAt (by decide)).hasDerivAt.prodMk
        (hY s hs).differentiableAt_one.hasDerivAt
    have hg : HasDerivAt g (D s (deriv T s, deriv Y s)) s :=
      (hF s hs).differentiableAt_one.hasFDerivAt.comp_hasDerivAt s hcurveDeriv
    have hsplit : (deriv T s, deriv Y s) =
        deriv T s • ((1 : ℝ), (0 : Space3)) + (0, deriv Y s) := by
      ext <;> simp [smul_eq_mul]
    have hcancel : d s * ((deriv T s : ℝ) : ℂ) = a s :=
      div_mul_cancel₀ _ (ht_ne s hs)
    have hweight : d s * D s (deriv T s, deriv Y s) = timeTerm s + spatialTerm s := by
      rw [hsplit, map_add, map_smul, Complex.real_smul, mul_add, ← mul_assoc, hcancel]
    simpa only [amplitudeTerm, hweight] using (hd s hs).differentiableAt_one.hasDerivAt.fun_mul hg
  have haCont : ContinuousOn a (Icc 0 l) := fun s hs => (ha s hs).continuousAt.continuousWithinAt
  have hdCont : ContinuousOn d (Icc 0 l) := fun s hs => (hd s hs).continuousAt.continuousWithinAt
  have hgCont : ContinuousOn g (Icc 0 l) := fun s hs =>
    ((hF s hs).comp s (hcurve s hs)).continuousAt.continuousWithinAt
  have hDCont : ContinuousOn D (Icc 0 l) := fun s hs =>
    (((hF s hs).fderiv_right (m := 0) (by decide)).comp s
      ((hcurve s hs).of_le (by decide))).continuousAt.continuousWithinAt
  have hd'Cont : ContinuousOn (deriv d) (Icc 0 l) := fun s hs =>
    ((hd s hs).derivWithin (m := 0) (by decide)).continuousAt.continuousWithinAt
  have hY'Cont : ContinuousOn (deriv Y) (Icc 0 l) := fun s hs =>
    ((hY s hs).derivWithin (m := 0) (by decide)).continuousAt.continuousWithinAt
  have htime : IntervalIntegrable timeTerm volume 0 l :=
    (haCont.mul (hDCont.clm_apply continuousOn_const)).intervalIntegrable_of_Icc hl.le
  have hamplitude : IntervalIntegrable amplitudeTerm volume 0 l :=
    (hd'Cont.mul hgCont).intervalIntegrable_of_Icc hl.le
  have hspatial : IntervalIntegrable spatialTerm volume 0 l :=
    (hdCont.mul (hDCont.clm_apply (continuousOn_const.prodMk hY'Cont))).intervalIntegrable_of_Icc hl.le
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s hs => hproduct s (uIcc_of_le hl.le ▸ hs)) (hamplitude.add (htime.add hspatial))
  have hzero : d 0 = 0 := by simp [d, ha₀]
  have hlzero : d l = 0 := by simp [d, ha₁]
  rw [intervalIntegral.integral_add hamplitude (htime.add hspatial),
    intervalIntegral.integral_add htime hspatial, hzero, hlzero, zero_mul, zero_mul, sub_zero] at hFTC
  change (∫ s in (0 : ℝ)..l, timeTerm s) =
    -(∫ s in (0 : ℝ)..l, amplitudeTerm s) - (∫ s in (0 : ℝ)..l, spatialTerm s)
  linear_combination hFTC

end QG.Scalar.Fields
