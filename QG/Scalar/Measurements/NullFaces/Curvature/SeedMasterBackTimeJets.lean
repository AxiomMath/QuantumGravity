import QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterBackChartJets

/-! Time derivatives of each separated harmonic component. -/

noncomputable section

open QG.ScalarModel
open QG.ScalarModel.Null (QuotientPoint)
open scoped ContDiff

namespace QG.Scalar.Laboratory

open private base from QG.Scalar.Measurements.NullFaces.Charts.FacePastAngularEinstein
open private flatRicci_directions from QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciRadial
open private angularSliceDeriv angularSliceDeriv_eq
  from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet

set_option autoImplicit false

/-- For a sphere factor with zero time jets, the time derivative acts
on the quotient factor and the angular derivative acts on the sphere factor. -/
theorem seedMasterBackTime_separatedJets {g : QuotientPoint → ℝ} {f : Function4} {p : Four}
    (hg : ContDiffAt ℝ 2 g (base p)) (hf : ContDiffAt ℝ 2 f p)
    (hZero : ∀ k : Index, d4 f 0 p = 0 ∧ d4 (d4 f 0) k p = 0) :
    let t (q : Four) := g (base q) * f q
    d4 t 0 p = angularSliceDeriv g (base p) * f p ∧
      ∀ i : Index, i = 2 ∨ i = 3 →
        d4 (d4 t 0) i p = angularSliceDeriv g (base p) * d4 f i p := by
  intro t
  have hDiff := hg.differentiableAt two_ne_zero
  have hTime : flatRicci_directions 0 = (1,0) := rfl
  have hGu := angularSliceDeriv_eq hDiff
  refine ⟨?_, fun i hi => ?_⟩
  · rw [seedMasterChart_d4_sep hDiff (hf.differentiableAt two_ne_zero), hTime, ← hGu,
      (hZero 0).1, mul_zero, add_zero]
  · have hDir : flatRicci_directions i = 0 := by
      rcases hi with rfl | rfl <;> rfl
    rw [seedMasterChart_d4d4_sep hg hf]
    dsimp only
    rw [hDir, hTime]
    simp only [map_zero, zero_mul, zero_add, (hZero i).2, mul_zero, add_zero, hGu]

end QG.Scalar.Laboratory
