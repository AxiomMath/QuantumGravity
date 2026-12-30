import QG.Scalar.Measurements.Stations.Ward.StationWardRectangle
import QG.Scalar.Measurements.NullFaces.Charts.SeedUpperBondi

/-! Time-window identity for a conserved Ward current. -/

noncomputable section

open MeasureTheory Set
open scoped ContDiff Interval

namespace QG.Scalar.Measurements.Stations

open private angularSliceDeriv radialSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet

set_option autoImplicit false

open private angularSliceDeriv_eq from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private seedUpper_sliceU seedUpper_sliceR from QG.Scalar.Measurements.NullFaces.Charts.SeedUpperBondi

private theorem stationWardRectangle_eq {a l b : ℝ} (ha : a < l) (hb : 0 < b)
    (E F D : ℝ × ℝ → ℝ)
    (hE : ContinuousOn E (Icc a l ×ˢ Icc 0 b))
    (hF : ContinuousOn F (Icc a l ×ˢ Icc 0 b))
    (hD : ContinuousOn D (Icc a l ×ˢ Icc 0 b))
    (axis : ∀ t ∈ Icc a l, F (t,0) = 0)
    (rim : ∀ t ∈ Icc a l, F (t,b) = 0)
    (reg : ∀ p ∈ Icc a l ×ˢ Icc 0 b, 0 < p.2 →
      ContDiffAt ℝ 1 E p ∧ ContDiffAt ℝ 1 F p ∧
      angularSliceDeriv E p + radialSliceDeriv F p = D p) :
    (∫ r in (0:ℝ)..b, E (a,r)) + (∫ t in a..l, ∫ r in (0:ℝ)..b, D (t,r)) =
      ∫ r in (0:ℝ)..b, E (l,r) := by
  refine le_antisymm (stationWardRectangle ha hb E F E F D hE hF hD axis rim
    (fun _ _ _ => ⟨rfl, rfl⟩) (fun p hp hr => ⟨(reg p hp hr).1, (reg p hp hr).2.1⟩)
    (fun p hp hr => (reg p hp hr).2.2.ge)) ?_
  have hNeg := stationWardRectangle ha hb (fun p => -E p) (fun p => -F p)
    (fun p => -E p) (fun p => -F p) (fun p => -D p) hE.neg hF.neg hD.neg
    (fun t ht => by rw [axis t ht, neg_zero])
    (fun t ht => by rw [rim t ht, neg_zero])
    (fun _ _ _ => ⟨rfl, rfl⟩)
    (fun p hp hr => ⟨(reg p hp hr).1.neg, (reg p hp hr).2.1.neg⟩)
    (fun p hp hr => by
      simp only [angularSliceDeriv, radialSliceDeriv, deriv.fun_neg]
      have h := (reg p hp hr).2.2
      dsimp only [angularSliceDeriv, radialSliceDeriv] at h
      linarith only [h])
  simp only [intervalIntegral.integral_neg] at hNeg
  linarith only [hNeg]

theorem stationWardSkewTime {s l b : ℝ} (hs : 0 < s) (hl : s < l) (hb : 0 < b)
    (E F G : ℝ × ℝ → ℝ)
    (hE : ContinuousOn E (Icc 0 l ×ˢ Icc 0 b))
    (hF : ContinuousOn F (Icc 0 l ×ˢ Icc 0 b))
    (hG : ∀ p ∈ Icc 0 l ×ˢ Icc 0 b, ContDiffAt ℝ 1 G p)
    (axis : ∀ t ∈ Icc 0 l, F (t,0) = 0)
    (rim : ∀ t ∈ Icc 0 l, F (t,b) = 0)
    (reg : ∀ p ∈ Icc 0 l ×ˢ Icc 0 b, 0 < p.2 →
      ContDiffAt ℝ 1 E p ∧ ContDiffAt ℝ 1 F p ∧
      angularSliceDeriv E p + radialSliceDeriv F p = 0) :
    (l-s)^3/6 * (∫ r in (0:ℝ)..b, E (0,r)) =
      ∫ t in s..l, ∫ r in (0:ℝ)..b,
        (t-s)*(l-t)*(E (t,r) - angularSliceDeriv G (t,r)) - (l+s-2*t)*G (t,r) := by
  have hHead : Icc 0 s ×ˢ Icc 0 b ⊆ Icc 0 l ×ˢ Icc 0 b :=
    prod_mono (Icc_subset_Icc_right hl.le) Subset.rfl
  have hStart := stationWardRectangle_eq hs hb E F (fun _ => 0)
    (hE.mono hHead) (hF.mono hHead) continuousOn_const
    (fun t ht => axis t (Icc_subset_Icc_right hl.le ht))
    (fun t ht => rim t (Icc_subset_Icc_right hl.le ht)) (fun p hp hr => reg p (hHead hp) hr)
  have hConserve : (∫ r in (0:ℝ)..b, E (0,r)) = ∫ r in (0:ℝ)..b, E (s,r) := by
    simpa only [intervalIntegral.integral_zero, add_zero] using hStart
  let w (t : ℝ) := (t-s)*(l-t)
  let primitive (t : ℝ) := (l-s)*(t-s)^2/2 - (t-s)^3/3
  -- Normalize the primitive at the terminal slice to read the flux at s.
  let H (t : ℝ) := primitive t - primitive l
  let A (p : ℝ × ℝ) := H p.1 * E p - w p.1 * G p
  let B (p : ℝ × ℝ) := H p.1 * F p
  let D (p : ℝ × ℝ) := w p.1 * (E p - angularSliceDeriv G p) - (l+s-2*p.1)*G p
  let rect := Icc s l ×ˢ Icc (0:ℝ) b
  have hSub : rect ⊆ Icc 0 l ×ˢ Icc 0 b :=
    prod_mono (Icc_subset_Icc_left hs.le) Subset.rfl
  have hShift : ContDiff ℝ 1 (fun t : ℝ => t-s) := contDiff_id.sub contDiff_const
  have hw : ContDiff ℝ 1 w := hShift.mul (contDiff_const.sub contDiff_id)
  have hPrimitive : ContDiff ℝ 1 primitive :=
    ((contDiff_const.mul (hShift.pow 2)).div_const 2).sub ((hShift.pow 3).div_const 3)
  have hH : ContDiff ℝ 1 H := hPrimitive.sub contDiff_const
  have hwPlane : ContDiff ℝ 1 (fun p : ℝ × ℝ => w p.1) := hw.comp contDiff_fst
  have hHPlane : ContDiff ℝ 1 (fun p : ℝ × ℝ => H p.1) := hH.comp contDiff_fst
  have hdw (t : ℝ) : HasDerivAt w (l+s-2*t) t := by
    refine (((hasDerivAt_id' t).sub_const s).mul
      ((hasDerivAt_id' t).const_sub l)).congr_deriv ?_
    ring
  have hdH (t : ℝ) : HasDerivAt H (w t) t := by
    have h := (hasDerivAt_id' t).sub_const s
    refine (((((h.fun_pow 2).const_mul (l-s)).div_const 2).sub
      ((h.fun_pow 3).div_const 3)).sub_const (primitive l)).congr_deriv ?_
    dsimp only [w]
    ring
  have hGC : ContinuousOn G rect := fun p hp => (hG p (hSub hp)).continuousAt.continuousWithinAt
  have hDG : ContinuousOn (angularSliceDeriv G) rect := by
    have hCG : ContinuousOn (fun p => fderiv ℝ G p (1,0)) rect := fun p hp =>
      ((((hG p (hSub hp)).fderiv_right (m := 0) (by simp)).clm_apply
        contDiffAt_const).continuousAt).continuousWithinAt
    exact hCG.congr (fun p hp => angularSliceDeriv_eq (hG p (hSub hp)).differentiableAt_one)
  have hAC : ContinuousOn A rect :=
    (hHPlane.continuous.continuousOn.mul (hE.mono hSub)).sub
      (hwPlane.continuous.continuousOn.mul hGC)
  have hBC : ContinuousOn B rect := hHPlane.continuous.continuousOn.mul (hF.mono hSub)
  have hDC : ContinuousOn D rect :=
    (hwPlane.continuous.continuousOn.mul ((hE.mono hSub).sub hDG)).sub
      ((continuous_const.sub (continuous_const.mul continuous_fst)).continuousOn.mul hGC)
  have hBalance (p : ℝ × ℝ) (hp : p ∈ rect) (hr : 0 < p.2) :
      ContDiffAt ℝ 1 A p ∧ ContDiffAt ℝ 1 B p ∧
      angularSliceDeriv A p + radialSliceDeriv B p = D p := by
    obtain ⟨hEp, hFp, hDiv⟩ := reg p (hSub hp) hr
    have hGp := hG p (hSub hp)
    refine ⟨(hHPlane.contDiffAt.mul hEp).sub (hwPlane.contDiffAt.mul hGp),
      hHPlane.contDiffAt.mul hFp, ?_⟩
    have hTime : angularSliceDeriv A p =
        (w p.1 * E p + H p.1 * angularSliceDeriv E p) -
          ((l+s-2*p.1) * G p + w p.1 * angularSliceDeriv G p) :=
      (((hdH p.1).mul (seedUpper_sliceU hEp.differentiableAt_one)).sub
        ((hdw p.1).mul (seedUpper_sliceU hGp.differentiableAt_one))).deriv
    have hSpace : radialSliceDeriv B p = H p.1 * radialSliceDeriv F p :=
      ((seedUpper_sliceR hFp.differentiableAt_one).const_mul (H p.1)).deriv
    rw [hTime, hSpace]
    calc
      _ = D p + H p.1 * (angularSliceDeriv E p + radialSliceDeriv F p) := by
        dsimp only [D]
        ring
      _ = D p := by rw [hDiv, mul_zero, add_zero]
  have hEnd := stationWardRectangle_eq hl hb A B D hAC hBC hDC
    (fun t ht => by
      change H t * F (t,0) = 0
      rw [axis t (Icc_subset_Icc_left hs.le ht), mul_zero])
    (fun t ht => by
      change H t * F (t,b) = 0
      rw [rim t (Icc_subset_Icc_left hs.le ht), mul_zero]) hBalance
  have hAs (r : ℝ) : A (s,r) = -((l-s)^3/6 * E (s,r)) := by
    dsimp only [A, H, primitive, w]
    ring
  have hAl (r : ℝ) : A (l,r) = 0 := by simp [A, H, w]
  simp only [hAs, hAl, intervalIntegral.integral_neg, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_zero] at hEnd
  rw [hConserve]
  change (l-s)^3/6 * (∫ r in (0:ℝ)..b, E (s,r)) = ∫ t in s..l, ∫ r in (0:ℝ)..b, D (t,r)
  linarith only [hEnd]

end QG.Scalar.Measurements.Stations
