import QG.Scalar.Geometry.Optical.Null
import QG.Scalar.Measurements.Stations.Optics.StationOpticalTerms
import QG.Scalar.Measurements.Stations.Optics.StationOpticalSlope
import QG.Scalar.Measurements.Stations.Optics.StationOpticalAxis

/-! Pull the registered fields back to the oriented null square. -/

noncomputable section
open Set QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open QG.Scalar.Measurements.Stations QG.Canonical.BH.FractionSymbol
open scoped ContDiff Topology

namespace QG.Scalar.Geometry.Optical

open private singletonPsi singletonLapse singletonShift from QG.Scalar.Measurements.NullFaces.Charts.FacePastSphericalTube

set_option autoImplicit false
set_option maxHeartbeats 900000

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {z : Label} {τ ε b : ℝ} {F : Plane → Plane}

def physical (e : Canonical.Background x) (z : Label) (F : Plane → Plane) : Fields where
  r := stationOpticalRadius e z F ∘ chart
  E := stationOpticalFactor e z F ∘ chart
  φ p := Canonical.waitScalar e [(z,0)] 0 ((F (chart p)).1, radialPoint (F (chart p)).2)

/-- The incoming field B is the derivative of signed area radius along
the past-directed incoming line, with parameter x. -/
theorem physical_B {p : Plane}
    (hr : DifferentiableAt ℝ (stationOpticalRadius e z F) (chart p)) :
    (physical e z F).B p = -fderiv ℝ (stationOpticalRadius e z F) (chart p) (1,-1) := by
  have hc : HasDerivAt (fun v => chart (p.1,v)) ((2:ℝ)⁻¹ • (1,-1) : Plane) p.2 := by
    simpa [chart,Prod.smul_mk,div_eq_mul_inv] using
      (((hasDerivAt_const p.2 p.1).add (hasDerivAt_id' p.2)).div_const 2).prodMk
        (((hasDerivAt_const p.2 p.1).sub (hasDerivAt_id' p.2)).div_const 2)
  have hd : DifferentiableAt ℝ (physical e z F).r p :=
    hr.comp p (by unfold chart; fun_prop)
  have hc' := hr.hasFDerivAt.comp_hasDerivAt (f := fun v => chart (p.1,v)) p.2 hc
  have h := (dv_hasDerivAt hd).unique hc'
  rw [Fields.B,h,map_smul,smul_eq_mul]
  ring

theorem physical_B_pos
    (S : StationOpticalSlice τ ε (singletonPsi e z) (singletonLapse e z)
      (seedUpper_speed (singletonPsi e z) (singletonLapse e z) (singletonShift e z)) F)
    {p : Plane} (hp : chart p ∈ stationOpticalSquare ε) :
    0 < (physical e z F).B p := by
  have hF := (S.smooth.contDiffAt ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hp)).differentiableAt
    (by simp)
  obtain ⟨_,hψ,_,hSlope⟩ := S.slope _ (S.image _ hp)
  have hJet := S.jets _ hp
  rw [physical_B (((hψ.comp _ hF).pow 2).mul hF.snd)]
  exact neg_pos.mpr (stationOpticalIncreasing hF hψ hSlope ⟨hJet.2.1,hJet.2.2.2⟩)

end QG.Scalar.Geometry.Optical
