import QG.Scalar.BlackHoles.Barriers.RadialWaves.HorizonPolar
import QG.Scalar.BlackHoles.Barriers.RadialWaves.CollarPotential
import QG.Scalar.BlackHoles.Barriers.RadialWaves.IncomingEquation
import QG.Scalar.BlackHoles.Barriers.RadialWaves.RelativeCalibration

/-! The two unit-mass comparison fields for a prescribed barrier. The same
incoming wave realizes the exterior normalization and the horizon trace. -/

noncomputable section
open Set QG.ScalarModel.Null QG.ScalarModel.BH
open QG.ScalarModel.BH.Late (comparison oneWave)
open QG.Canonical.BH.Late (advanced)
open scoped ContDiff

namespace QG.Scalar.Barriers

theorem paired_comparisons (F : Barrier) (i : ModeIndex) {k a : ℝ} {b : ℝ → ℝ}
    (hk : 0 < k) (ha₀ : 1.98 < a) (ha : a < 2) (hb : step (fun r => (1-b r)/2) 3 5) :
    ∃ A : Bool → Plane → ℂ, (∀ h, comparison F i k 1 b h (A h)) ∧
      advanced i k a b (A false) ∧
      ContDiffOn ℝ ∞ (A false) {p | 1.98 < p.2} ∧
      ContDiffOn ℝ ∞ (A true) {p | 2 < p.2} ∧
      ‖A false (0,2)‖^2 = Γ F i.type i.degree k := by
  obtain ⟨u, hA, hB⟩ := F.solutions i.type i.degree i.high k hk
  obtain ⟨v⟩ := horizonFactor_exists i.high hk u
  obtain ⟨Y, hY, hAdv, hR⟩ := incoming_of_horizonFactor (i := i) (F := F)
    v hA.symm hB.symm ha₀ ha hb (collarPotential_analytic i)
    (fun p hp => collarPotential_eq i hb p ⟨ha₀.trans hp.1, hp.2⟩)
  let A := fun h : Bool => if h then oneWave (i := i) u b 1 true else Y
  refine ⟨A, ?_, hAdv, contDiffOn_infty.mpr hR, oneWave_smooth hb u true, ?_⟩
  · rintro (_ | _)
    · exact hY
    · exact ⟨u, hA.symm, hB.symm, fun _ _ => rfl⟩
  · exact horizon_transmission hk (by linarith) ha hb hY hAdv
      (fun n => (hR n).mono (fun _ hp => ha₀.trans hp))

end QG.Scalar.Barriers
