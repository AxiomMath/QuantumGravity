import QG.Scalar.Measurements.NullFaces.Curvature.SeedRicciAngularTrace

/-! The clock term in the angular Ricci trace on the curved areal chart. -/

noncomputable section

open QG.ScalarModel QG.Scalar.Fields
open QG.ScalarModel.Null (QuotientPoint)
open QG.Scalar.Geometry.ADM (contDiffAt_metric_iff)
open scoped ContDiff Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open private base slopeR pole_coords from QG.Scalar.Measurements.NullFaces.Charts.FacePastAngularEinstein
open private flatBondiVariation from QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciRadial

set_option autoImplicit false

/-- With the background primitive identity, the two quotient terms in the
angular trace are the relative lapse and the derivative of the literal
clock entry. -/
theorem seedRicci_angularTrace_clock_of_chart
    {K E : QuotientPoint → ℝ} (T L U₁ U₂ C S : Function4) (u r : ℝ)
    (hr : r ≠ 0) (hk : K (u,r) ≠ 0)
    (hK : ContDiffAt ℝ 2 K (u,r)) (hE : ContDiffAt ℝ 2 E (u,r))
    (hV : HasDerivAt (fun s => s * E (u,s) / K (u,s)) (K (u,r)) r)
    (hm : ContDiffAt ℝ 2 (flatBondiVariation T L U₁ U₂ C S) (facePastArealPole u r)) :
    let p := facePastArealPole u r
    let k := K (u,r)
    let clock (s : ℝ) :=
      s * (T (facePastArealPole u s) + E (u,s) * (L (facePastArealPole u s) / K (u,s))) /
        K (u,s)
    let B := ricciVariation (facePastArealMetric K E) (flatBondiVariation T L U₁ U₂ C S) p
    (B 2 2 + B 3 3) / 4 =
      2 * (L p / k) + 2 / k * deriv clock r -
      (d4 (d4 L 2) 2 p + d4 (d4 L 3) 3 p) / (4*k) +
      (d4 (d4 C 2) 2 p - d4 (d4 C 3) 3 p + 2*d4 (d4 S 2) 3 p) / (16*r^2) +
      (d4 (d4 U₁ 1) 2 p + d4 (d4 U₂ 1) 3 p +
        2*(d4 U₁ 2 p + d4 U₂ 3 p)/r) / (4*k) := by
  intro p k clock B
  let w (s : ℝ) := facePastArealPole u s
  let e := E (u,r)
  let kr := slopeR K p
  let er := slopeR E p
  let l := L p / k
  let lr := d4 L 1 p / k - L p * kr / k^2
  have hW : HasDerivAt w (unit4 1) r := by
    simpa only [w, facePastArealPole, one_smul] using
      (((hasDerivAt_id' r).smul_const (unit4 1)).const_add (u • unit4 0))
  have hAlong {F : Function4} (hF : DifferentiableAt ℝ F p) :
      HasDerivAt (fun s => F (w s)) (d4 F 1 p) r :=
    hF.hasFDerivAt.comp_hasDerivAt r hW
  have hSlice {F : QuotientPoint → ℝ} (hF : DifferentiableAt ℝ F (u,r)) :
      HasDerivAt (fun s => F (u,s)) (slopeR F p) r := by
    have hLine : HasDerivAt (fun s : ℝ => (u,s)) (0,1) r :=
      (hasDerivAt_const r u).prodMk (hasDerivAt_id' r)
    have h := hF.hasFDerivAt.comp_hasDerivAt r hLine
    unfold slopeR
    rw [show base p = (u,r) from (pole_coords u r).1]
    exact h
  have hKr := hSlice (hK.differentiableAt two_ne_zero)
  have hEr := hSlice (hE.differentiableAt two_ne_zero)
  have hTr := hAlong (F := T) ((contDiffAt_metric_iff.mp hm 0 0).differentiableAt two_ne_zero)
  have hLr := hAlong (F := L) ((contDiffAt_metric_iff.mp hm 0 1).differentiableAt two_ne_zero)
  have hClock : HasDerivAt clock _ r :=
    ((hasDerivAt_id' r).mul (hTr.add (hEr.mul (hLr.div hKr hk)))).div hKr hk
  have hPrimitive := ((hasDerivAt_id' r).mul hEr).div hKr hk
  change HasDerivAt (fun s => s * E (u,s) / K (u,s)) _ r at hPrimitive
  have hRadial :
      2 / k * ((T p + 2*e*l)/k + r*(d4 T 1 p + 2*er*l + e*lr)/k -
        r*(T p + 2*e*l)*kr/k^2) =
      2 / k * (deriv clock r + l * deriv (fun s => s * E (u,s) / K (u,s)) r) := by
    rw [hClock.deriv, hPrimitive.deriv]
    simp only [Pi.mul_apply, Pi.div_apply, Pi.add_apply]
    dsimp only [k, e, l, lr, er, kr, w]
    field_simp [hk]
    ring
  have hTrace := seedRicci_angularTraceVariation_of_chart T L U₁ U₂ C S u r hr hk hK hE hm
  change (B 2 2 + B 3 3) / 4 =
    2 / k * ((T p + 2*e*l)/k + r*(d4 T 1 p + 2*er*l + e*lr)/k -
      r*(T p + 2*e*l)*kr/k^2) - _ + _ + _ at hTrace
  rw [hTrace, hRadial, hV.deriv]
  change 2 / k * (deriv clock r + l * k) - _ + _ + _ =
    2 * l + 2 / k * deriv clock r - _ + _ + _
  field_simp [show k ≠ 0 from hk, hr]
  ring

end QG.Scalar.Laboratory
