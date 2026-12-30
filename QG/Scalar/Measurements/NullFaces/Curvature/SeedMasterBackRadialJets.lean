import QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterBackRadialSetup

/-! Radial and angular jets of each separated component. -/

noncomputable section

open Filter QG.ScalarModel
open QG.ScalarModel.Null (QuotientPoint)
open scoped ContDiff Topology

namespace QG.Scalar.Laboratory

open private base from QG.Scalar.Measurements.NullFaces.Charts.FacePastAngularEinstein
open private flatRicci_directions from QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciRadial
open private radialSliceDeriv radialSliceDeriv_eq radialSliceDeriv_contDiffAt
  from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private seedMasterReduced_radial_congr from QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterReducedCalculus

set_option autoImplicit false

theorem seedMasterBackRadial_separatedJets {g : QuotientPoint → ℝ} {f : Function4} {p : Four}
    (hg : ContDiffAt ℝ 2 g (base p)) (hf : ContDiffAt ℝ 2 f p)
    (hZero : ∀ k : Index, d4 f 1 p = 0 ∧ d4 (d4 f 1) k p = 0) :
    let t (q : Four) := g (base q) * f q
    d4 t 1 p = radialSliceDeriv g (base p) * f p ∧
    d4 (d4 t 1) 1 p = radialSliceDeriv (radialSliceDeriv g) (base p) * f p ∧
    ∀ i : Index, i = 2 ∨ i = 3 →
      d4 t i p = g (base p) * d4 f i p ∧
      d4 (d4 t 1) i p = radialSliceDeriv g (base p) * d4 f i p ∧
      ∀ k : Index, k = 2 ∨ k = 3 →
        d4 (d4 t k) i p = g (base p) * d4 (d4 f k) i p := by
  intro t
  have hDiff := hg.differentiableAt two_ne_zero
  have hfDiff := hf.differentiableAt two_ne_zero
  have hR : flatRicci_directions 1 = (0,1) := rfl
  have hDir (i : Index) (hi : i = 2 ∨ i = 3) : flatRicci_directions i = 0 := by
    rcases hi with rfl | rfl <;> rfl
  have hgr := radialSliceDeriv_eq hDiff
  have hgq : radialSliceDeriv g =ᶠ[𝓝 (base p)] fun q => fderiv ℝ g q (0,1) :=
    (hg.eventually (by simp)).mono fun _ hq => radialSliceDeriv_eq (hq.differentiableAt two_ne_zero)
  have hgrr : radialSliceDeriv (radialSliceDeriv g) (base p) =
      fderiv ℝ (fun q => fderiv ℝ g q (0,1)) (base p) (0,1) := by
    rw [radialSliceDeriv_eq (radialSliceDeriv_contDiffAt (m := 1) hg).differentiableAt_one,
      hgq.fderiv_eq]
  refine ⟨?_,?_,fun i hi => ⟨?_,?_,fun k hk => ?_⟩⟩
  · rw [seedMasterChart_d4_sep hDiff hfDiff,hR,← hgr,(hZero 1).1,mul_zero,add_zero]
  · rw [seedMasterChart_d4d4_sep hg hf]
    dsimp only
    rw [hR,← hgrr,(hZero 1).1,(hZero 1).2]
    ring
  · rw [seedMasterChart_d4_sep hDiff hfDiff,hDir i hi,map_zero,zero_mul,zero_add]
  · rw [seedMasterChart_d4d4_sep hg hf]
    dsimp only
    rw [hDir i hi,hR]
    simp only [map_zero,zero_mul,zero_add,(hZero i).2,mul_zero,add_zero,hgr]
  · rw [seedMasterChart_d4d4_sep hg hf]
    dsimp only
    rw [hDir i hi,hDir k hk]
    simp

end QG.Scalar.Laboratory
