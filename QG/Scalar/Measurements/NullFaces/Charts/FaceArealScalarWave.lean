import QG.Scalar.Measurements.NullFaces.Charts.FacePastAngularEinstein

/-! The spherical scalar wave in the same stereographic areal chart. -/

noncomputable section
open QG.ScalarModel QG.Scalar.Geometry QG.Scalar.Geometry.Gauge Filter Matrix
open scoped ContDiff Topology

namespace QG.Scalar.Laboratory

open private base radius sphereFactor sphereFactor_pos pole_coords gammaTable gamma_areal
  arealInverse areal_inverse base_d4 slopeU slopeR dconst
  from QG.Scalar.Measurements.NullFaces.Charts.FacePastAngularEinstein
open private angularSliceDeriv radialSliceDeriv angularSliceDeriv_eq radialSliceDeriv_eq
  radial_angular_comm from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet

set_option autoImplicit false

/-- Contraction of the original scalar wave operator against the signed
areal metric. Both choices of the mixed sign use the same identity. -/
theorem faceAreal_scalarWave {K E Φ : (ℝ × ℝ) → ℝ} {u r : ℝ} (hr : r ≠ 0)
    (hK : DifferentiableAt ℝ K (u,r)) (hE : DifferentiableAt ℝ E (u,r)) (hk : K (u,r) ≠ 0)
    (hΦ : ContDiffAt ℝ 2 Φ (u,r)) :
    let a := (u,r)
    let k := K a
    let e := E a
    let U := angularSliceDeriv Φ
    let R := radialSliceDeriv Φ
    box (facePastArealMetric K E) (fun p => Φ (base p)) (facePastArealPole u r) =
      2 / k * radialSliceDeriv U a + e / k^2 * radialSliceDeriv R a + 2 / (r*k) * U a +
      ((radialSliceDeriv E a*k - e*radialSliceDeriv K a) / k^3 + 2*e/(r*k^2)) * R a := by
  let p := facePastArealPole u r
  let U := angularSliceDeriv Φ
  let R := radialSliceDeriv Φ
  have hb : base p = (u,r) := (pole_coords u r).1
  have hrad : radius p = r := (pole_coords u r).2.1
  have hBase : ContinuousAt base p := ((coordinate 0).prod (coordinate 1)).continuous.continuousAt
  have hBt : Tendsto base (𝓝 p) (𝓝 (u,r)) := hb ▸ hBase
  have hGrad : ∀ᶠ q in 𝓝 p, ∀ i : Index,
      d4 (fun y => Φ (base y)) i q = ![U (base q),R (base q),0,0] i := by
    filter_upwards [hBt.eventually (hΦ.eventually (by norm_num))] with q hq i
    have hDiff := hq.differentiableAt (by norm_num)
    rw [base_d4 hDiff]
    simp only [U,R,angularSliceDeriv_eq hDiff,radialSliceDeriv_eq hDiff,slopeU,slopeR]
  have hOp (i j : Index) : d4 (d4 (fun y => Φ (base y)) j) i p =
      d4 (fun q => ![U (base q),R (base q),0,0] j) i p := by
    have hEq : d4 (fun y => Φ (base y)) j =ᶠ[𝓝 p] (fun q => ![U (base q),R (base q),0,0] j) :=
      hGrad.mono fun _ h => h j
    exact congrArg (fun D : Four →L[ℝ] ℝ => D (unit4 i)) hEq.fderiv_eq
  have hD : ContDiffAt ℝ 1 (fderiv ℝ Φ) (u,r) := hΦ.fderiv_right (by norm_num)
  have hDU : DifferentiableAt ℝ U (u,r) := by
    apply ((hD.clm_apply contDiffAt_const).differentiableAt (by norm_num)).congr_of_eventuallyEq
    exact (hΦ.eventually (by norm_num)).mono fun q hq => angularSliceDeriv_eq (hq.differentiableAt (by norm_num))
  have hDR : DifferentiableAt ℝ R (u,r) := by
    apply ((hD.clm_apply contDiffAt_const).differentiableAt (by norm_num)).congr_of_eventuallyEq
    exact (hΦ.eventually (by norm_num)).mono fun q hq => radialSliceDeriv_eq (hq.differentiableAt (by norm_num))
  have hMU := base_d4 (hb.symm ▸ hDU) 1
  have hMR := base_d4 (hb.symm ▸ hDR) 0
  have hRR := base_d4 (hb.symm ▸ hDR) 1
  have hMix : angularSliceDeriv R (u,r) = radialSliceDeriv U (u,r) := (radial_angular_comm hΦ).symm
  have hΓ (i : Index) := gamma_areal (E := E) (hb.symm ▸ hK) (hb.symm ▸ hE)
    (hb.symm ▸ hk) (hrad.symm ▸ hr) i
  have hΓ' (i j k : Index) : connection (facePastArealMetric K E) p k i j =
      gammaTable K E i p k j := by rw [← hΓ i,gamma_apply]
  change box (facePastArealMetric K E) (fun p => Φ (base p)) p = _
  simp [box,Fin.sum_univ_four,areal_inverse (E := E) (hb.symm ▸ hk) (hrad.symm ▸ hr),
    arealInverse,gammaTable,hΓ',hGrad.self_of_nhds,hOp,dconst,hMU,hMR,hRR,hb,hrad,
    slopeU,slopeR,← angularSliceDeriv_eq hDR,← radialSliceDeriv_eq hDU,← radialSliceDeriv_eq hDR,
    ← radialSliceDeriv_eq hK,← radialSliceDeriv_eq hE,hMix]
  have hSphere : sphereFactor p ≠ 0 := (sphereFactor_pos p).ne'
  field_simp
  ring

end QG.Scalar.Laboratory
