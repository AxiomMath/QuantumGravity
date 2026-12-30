import QG.Scalar.Fields.Newton.Cubic.NewtonRaysEntrance
import QG.Scalar.Laboratory.NewtonTensorFlow
import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialPlanckFlux

/-! Zero Planck flux on the fixed Newton trials and their actual signed paths. -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Scattering

open ScalarModel
open private mate_config_energy from QG.Scalar.Laboratory.NewtonTensorFlow

private theorem trialPlanckFlux_config (c : Constants) (f : Test) (a : ℝ) :
    flux (energyData c (a • configPulse f)) = 0 := by
  let y := energyData c (a • configPulse f)
  have hMate : realMate y = y := mate_config_energy f a
  have hEven (k : Space3) : ScalarModel.sq y (-k) = ScalarModel.sq y k := by
    calc
      ScalarModel.sq y (-k) = ScalarModel.sq (realMate y) k := by simp [ScalarModel.sq, realMate]
      _ = ScalarModel.sq y k := by rw [hMate]
  exact trialPlanckFlux_even hEven

/-- Each of the four two-pulse loads, the two one-pulse reference loads and
the configuration load has zero incoming Planck flux. -/
theorem trialPlanckFlux_trial (c : Constants) {p q f : Test} {E : TT} {z h : Label}
    (hz : Fields.NewtonTrial p q f E z h) (a : ℝ) :
    flux (energyData c (a • z)) = 0 := by
  rcases hz with ⟨i, j, rfl, _⟩ | ⟨j, rfl, _⟩ | ⟨rfl, _⟩
  · have hLabel : fairSign i • momentumPulse p + fairSign j • momentumPulse q =
        momentumPulse (fairSign i • p + fairSign j • q) := by
      simp [momentumPulse]
    rw [hLabel]
    exact trialPlanckFlux_momentum c _ a
  · rw [smul_smul]
    exact trialPlanckFlux_momentum c q _
  · exact trialPlanckFlux_config c f a

/-- The same zero flux holds on every allowed date of the original signed
entrance by its conserved flux charge. -/
theorem trialPlanckFlux_path {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {S : History → Tangent} {p q f : Test} {E : TT} {z h : Label}
    (hz : Fields.NewtonTrial p q f E z h) {a δ T : ℝ}
    (hs : Geometry.ShortSignedEntrance e S (a • z) δ T) (t : ℝ) (ht : |t| ≤ T) :
    flux (e.flow (energyData c (a • z)) t) = 0 :=
  (hs.charges t ht).2.2.trans (trialPlanckFlux_trial c hz a)

end QG.Scalar.Scattering
