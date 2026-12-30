import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterOddWave

/-! Reverse the odd master rescaling at a positive-radius chart point. -/

noncomputable section

open Filter Set QG.ScalarModel QG.ScalarModel.Null
open scoped ContDiff Topology

namespace QG.Scalar.Laboratory

open private angularSliceDeriv radialSliceDeriv radialSliceDeriv_contDiffAt
  from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private seedUpper_sliceR from QG.Scalar.Measurements.NullFaces.Charts.SeedUpperBondi
open private seedMasterOdd_angular_contDiffAt from QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterOddWave

set_option autoImplicit false
set_option maxHeartbeats 950000

/-- Multiplying the normalized odd master by the radius recovers the
balance for the unnormalized momentum. -/
theorem seedMasterBackOdd_balance
    {d T : QuotientPoint → ℝ} {p : QuotientPoint} (a k scale : ℝ)
    (hr : p.2 ≠ 0) (hs : scale ≠ 0)
    (hT : ContDiff ℝ ∞ T) (hd : ContDiffAt ℝ 1 d p)
    (hdr : radialSliceDeriv d p = (k - d p) / p.2)
    (hWave : 2 * radialSliceDeriv (angularSliceDeriv T) p =
      radialSliceDeriv (fun q => d q * radialSliceDeriv T q) p -
        (a * k - 3 * (k - d p)) * T p / p.2^2) :
    let Q (q : QuotientPoint) := q.2 * T q / scale
    2 * radialSliceDeriv (angularSliceDeriv Q) p -
      2 * angularSliceDeriv Q p / p.2 -
      radialSliceDeriv (fun q => d q * radialSliceDeriv Q q) p +
      2 * d p * radialSliceDeriv Q p / p.2 + (a - 2) * k * Q p / p.2^2 = 0 := by
  intro Q
  have hT₂ : ContDiff ℝ 2 T := hT.of_le (by simp)
  have hTu := (seedMasterOdd_angular_contDiffAt hT₂.contDiffAt).differentiableAt_one (x := p)
  have hTr := (radialSliceDeriv_contDiffAt (m := 1)
    (hT₂.contDiffAt (x := p))).differentiableAt_one
  have hQu : angularSliceDeriv Q = fun q => q.2 * angularSliceDeriv T q / scale := by
    funext q
    change deriv (fun u => q.2 * T (u,q.2) / scale) q.1 = _
    rw [deriv_div_const, deriv_const_mul_field]
    rfl
  have hQr : radialSliceDeriv Q = fun q =>
      (T q + q.2 * radialSliceDeriv T q) / scale := by
    funext q
    change deriv (fun r => r * T (q.1,r) / scale) q.2 = _
    simpa only [one_mul] using
      (((hasDerivAt_id' q.2).fun_mul
        (seedUpper_sliceR (hT₂.differentiable two_ne_zero q))).div_const scale).deriv
  have hQur : radialSliceDeriv (angularSliceDeriv Q) p =
      (angularSliceDeriv T p + p.2 * radialSliceDeriv (angularSliceDeriv T) p) / scale := by
    rw [hQu]
    change deriv (fun r => r * angularSliceDeriv T (p.1,r) / scale) p.2 = _
    simpa only [one_mul] using
      (((hasDerivAt_id' p.2).fun_mul (seedUpper_sliceR hTu)).div_const scale).deriv
  have hSplit : (fun q => d q * radialSliceDeriv Q q) = (fun q =>
      (d q * T q + q.2 * (d q * radialSliceDeriv T q)) / scale) := by
    funext q
    rw [hQr]
    ring
  have hQFlux : radialSliceDeriv (fun q => d q * radialSliceDeriv Q q) p =
      (radialSliceDeriv d p * T p + d p * radialSliceDeriv T p +
        (d p * radialSliceDeriv T p +
          p.2 * radialSliceDeriv (fun q => d q * radialSliceDeriv T q) p)) / scale := by
    rw [hSplit]
    have hL := (seedUpper_sliceR hd.differentiableAt_one).fun_mul
      (seedUpper_sliceR (hT₂.differentiable two_ne_zero p))
    have hR := (hasDerivAt_id' p.2).fun_mul
      (seedUpper_sliceR (f := fun q => d q * radialSliceDeriv T q)
        (hd.differentiableAt_one.mul hTr))
    change deriv (fun r => (d (p.1,r) * T (p.1,r) +
      r * (d (p.1,r) * radialSliceDeriv T (p.1,r))) / scale) p.2 = _
    simpa only [one_mul, Prod.eta] using ((hL.fun_add hR).div_const scale).deriv
  rw [hQur, hQu, hQFlux, hQr, hdr]
  dsimp only [Q]
  linear_combination (norm := (field_simp [hr, hs]; ring)) (p.2 / scale) * hWave

end QG.Scalar.Laboratory
