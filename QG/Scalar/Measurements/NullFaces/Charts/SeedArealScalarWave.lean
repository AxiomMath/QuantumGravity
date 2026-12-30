import QG.Scalar.Measurements.NullFaces.Charts.FaceArealScalarWave
import QG.Scalar.Measurements.NullFaces.Charts.SeedArealRadialEinstein

/-! The spherical scalar wave on the original registered incoming face. -/

noncomputable section
open QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Geometry QG.Scalar.Geometry.Gauge Filter Set Matrix
open scoped ContDiff Topology

namespace QG.Scalar.Laboratory

open QG.Canonical.BH.FractionSymbol
open private base pole_coords stereoChart areal_det_unit
  from QG.Scalar.Measurements.NullFaces.Charts.FacePastAngularEinstein
open private arealPullback from QG.Scalar.Measurements.NullFaces.Charts.SeedArealRadialEinstein
open private angularSliceDeriv radialSliceDeriv angularSliceDeriv_eq radialSliceDeriv_eq
  from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private box_congr from QG.Scalar.Geometry.Spacetime.IsometryConnection

set_option autoImplicit false

/-- On the incoming areal chart of the signed seed, the canonical scalar
obeys the spherical characteristic equation of Volume III. -/
theorem SeedDiamondRawInputs.scalarWave {c : Constants} {x : Realized c}
    {e : QG.Canonical.Background x} {z : Label} {τ b : ℝ} (D : SeedDiamondRawInputs e z τ b)
    {χ : Test} {θ : Param} (hχ : Completion χ) (hz : Seed c χ θ z)
    {a : QuotientPoint} (ha : a ∈ D.U ×ˢ D.S) (hr : 0 < a.2) :
    let U := angularSliceDeriv D.fields.φ
    let R := radialSliceDeriv D.fields.φ
    2 * (U a + a.2 * radialSliceDeriv U a) =
      D.fields.k a * R a + D.fields.V a * (radialSliceDeriv R a + R a / a.2) := by
  rcases a with ⟨u,r⟩
  let p := facePastArealPole u r
  let ψ := stereoChart D.q
  let g := QG.Canonical.waitMetric e [(z,0)] 0
  let f := QG.Canonical.waitScalar e [(z,0)] 0
  let K := D.fields.k
  let V := D.fields.V
  let E (a : QuotientPoint) := K a * (V a / a.2)
  let Φ := D.fields.φ
  let O := Ioo (-τ) τ ×ˢ (univ : Set Space3)
  have hb : base p = (u,r) := (pole_coords u r).1
  have hrad := (pole_coords u r).2.1
  have hk : K (u,r) ≠ 0 := (D.fields.k_pos _ ha).ne'
  have hO : IsOpen O := isOpen_Ioo.prod isOpen_univ
  have hψO : ψ p ∈ O := ⟨D.date _ (hb.symm ▸ ha),mem_univ _⟩
  have hNear := (D.open_u.prod D.open_s).mem_nhds ha
  have hK := D.fields.smooth.1.contDiffAt hNear
  have hV := D.fields.smooth.2.1.contDiffAt hNear
  have hΦ : ContDiffAt ℝ 2 Φ (u,r) := (D.fields.smooth.2.2.contDiffAt hNear).of_le (by simp)
  have hKd : DifferentiableAt ℝ K (u,r) := hK.differentiableAt (by simp)
  have hE : ContDiffAt ℝ ∞ E (u,r) := hK.mul (hV.div contDiffAt_snd hr.ne')
  have hEd : DifferentiableAt ℝ E (u,r) := hE.differentiableAt (by simp)
  obtain ⟨hψ,hPull,hScalar⟩ := arealPullback D ha hr
  have hA : IsUnit (facePastArealMetric (-K) E p).det :=
    areal_det_unit (hb.symm ▸ (neg_ne_zero.mpr hk)) (hrad.symm ▸ hr.ne')
  have hDet : (jacobian ψ p).det * (g (ψ p)).det * (jacobian ψ p).det ≠ 0 := by
    have h : (pullMetric ψ g p).det ≠ 0 := hPull.eq_of_nhds.symm ▸ hA.ne_zero
    simpa only [pullMetric,Matrix.det_mul,Matrix.det_transpose] using h
  have hJ : IsUnit (jacobian ψ p).det := isUnit_iff_ne_zero.mpr fun h => by simp [h] at hDet
  have hG : IsUnit (g (ψ p)).det := isUnit_iff_ne_zero.mpr fun h => by simp [h] at hDet
  obtain ⟨W,hW,hψW⟩ := hψ.contDiffOn (m := 2) (by norm_num) (by norm_num)
  obtain ⟨U,hUW,hU,hp⟩ := mem_nhds_iff.mp hW
  obtain ⟨_,_,_,_,hg,hf,_,_,_,hEinstein⟩ := seedRaw_regularFields (e := e) hχ hz D.regular
  have hBox : box (facePastArealMetric (-K) E) (fun p => Φ (base p)) p = 0 := by
    change box (facePastArealMetric (-K) E) (Φ ∘ base) p = 0
    rw [← box_congr hPull hScalar,box_pullback_on hU hO hp hψO (hψW.mono hUW)
      (fun i j => (hg i j).of_le (by simp)) (hf.of_le (by simp)) (fun y hy => (hEinstein y hy).1) hJ hG]
    exact congrArg Prod.snd (hEinstein (ψ p) hψO).2
  have hVr := D.fields.radialEinstein (u,r) ha hr
  have hAxis : HasDerivAt (fun s : ℝ => (u,s)) ((0,1) : ℝ × ℝ) r :=
    (hasDerivAt_const r u).prodMk (hasDerivAt_id' r)
  have hKr : HasDerivAt (fun s => K (u,s)) (radialSliceDeriv K (u,r)) r := by
    change HasDerivAt (K ∘ Prod.mk u) (radialSliceDeriv K (u,r)) r
    rw [radialSliceDeriv_eq hKd]
    exact hKd.hasFDerivAt.comp_hasDerivAt r hAxis
  have hEr : radialSliceDeriv E (u,r) =
      radialSliceDeriv K (u,r) * (V (u,r)/r) +
        K (u,r) * ((K (u,r)*r - V (u,r)) / r^2) := by
    have h := (hKr.fun_mul (hVr.fun_div (hasDerivAt_id' r) hr.ne')).deriv
    change deriv (fun s => K (u,s) * (V (u,s) / s)) r = _
    simpa [K,V] using h
  have hNeg : radialSliceDeriv (-K) (u,r) = -radialSliceDeriv K (u,r) := hKr.neg.deriv
  rw [faceAreal_scalarWave hr.ne' hKd.neg hEd (neg_ne_zero.mpr hk) hΦ,hEr,hNeg] at hBox
  simp only [E,Pi.neg_apply] at hBox
  field_simp [hr.ne',hk] at hBox
  change 2 * (angularSliceDeriv Φ (u,r) + r * radialSliceDeriv (angularSliceDeriv Φ) (u,r)) =
    K (u,r) * radialSliceDeriv Φ (u,r) +
      V (u,r) * (radialSliceDeriv (radialSliceDeriv Φ) (u,r) + radialSliceDeriv Φ (u,r)/r)
  have hPoly : K (u,r) *
      (r * (2 * (angularSliceDeriv Φ (u,r) + r * radialSliceDeriv (angularSliceDeriv Φ) (u,r)) -
        K (u,r) * radialSliceDeriv Φ (u,r) -
        V (u,r) * radialSliceDeriv (radialSliceDeriv Φ) (u,r)) -
        V (u,r) * radialSliceDeriv Φ (u,r)) = 0 := by
    linear_combination -hBox
  have hWave := (mul_eq_zero.mp hPoly).resolve_left hk
  field_simp [hr.ne']
  linear_combination hWave

end QG.Scalar.Laboratory
