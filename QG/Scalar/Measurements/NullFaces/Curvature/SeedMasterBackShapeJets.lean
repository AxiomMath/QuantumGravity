import QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterBackTimeJets
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterReducedCalculus

/-! The separated time-radial jet in the trace-free angular rows. -/

noncomputable section

open Filter QG.ScalarModel
open QG.ScalarModel.Null (QuotientPoint)
open QG.Scalar.Geometry.Gauge (coordinate)
open QG.Scalar.Geometry.ADM (d4_comm_at)
open scoped ContDiff Topology

namespace QG.Scalar.Laboratory

open private base from QG.Scalar.Measurements.NullFaces.Charts.FacePastAngularEinstein
open private angularSliceDeriv radialSliceDeriv angularSliceDeriv_eq radialSliceDeriv_eq
  from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private seedMasterReduced_angular_smooth from QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterReducedCalculus

set_option autoImplicit false

theorem seedMaster_backShape_timeRadialJet {g : QuotientPoint → ℝ} {f : Function4} {p : Four}
    (hg : ContDiffAt ℝ 2 g (base p)) (hf : ContDiffAt ℝ 2 f p)
    (h0 : d4 f 0 p = 0) (h1 : d4 f 1 p = 0) (h01 : d4 (d4 f 0) 1 p = 0) :
    let X (q : Four) := g (base q) * f q
    d4 (d4 X 1) 0 p = radialSliceDeriv (angularSliceDeriv g) (base p) * f p := by
  intro X
  have hUpper : (fun q => fderiv ℝ g q (1,0)) =ᶠ[𝓝 (base p)] angularSliceDeriv g :=
    (hg.eventually (by simp)).mono fun _ hq => (angularSliceDeriv_eq (hq.differentiableAt two_ne_zero)).symm
  have hSep : ContDiffAt ℝ 2 X p :=
    (hg.comp p (((coordinate 0).prod (coordinate 1)).contDiff.contDiffAt)).mul hf
  rw [d4_comm_at hSep 1 0,seedMasterChart_d4d4_sep hg hf]
  dsimp only
  rw [h0,h1,h01]
  simp only [mul_zero,add_zero]
  change fderiv ℝ (fun q => fderiv ℝ g q (1,0)) (base p) (0,1) * f p = _
  rw [hUpper.fderiv_eq,radialSliceDeriv_eq (seedMasterReduced_angular_smooth hg).differentiableAt_one]

end QG.Scalar.Laboratory
