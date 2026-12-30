import QG.Scalar.Geometry.MassVariation.MixedSelectedVacuumRigidity
import QG.Scalar.Geometry.MassVariation.MassRayActualValueCoordinates

/-! The actual selected solve supplies the mass-density envelope and
hence the calibration branch on every regular mixed ray. -/

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ContDiff Topology

namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.ScalarModel.BH QG.Canonical QG.Canonical.BH.Calibration QG.Geometry

/-- Every smooth energy direction through a selected entrance has an
integrable envelope for the two derivatives of its original mass density. -/
theorem continuation_selected_mixed_dominatedMassRay
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) (a : ℝ) {v : Amp}
    (hv : SmoothEnergy (toEnergy units v))
    {d : ℝ} (hd : 0 < d) {B : ℕ → ℝ}
    (hChart : Canonical.BH.onBranch (A.y a) (A.a a) 6 d B (A.solve a)) :
    DominatedMassRay (massRayDensity (A.y a) (A.solve a) v) := by
  let w := toEnergy units (normalizedCovariance v)
  have hy : SmoothEnergy (A.y a) := (A.lift a).2.1
  have hw : SmoothEnergy w := normalizedCovariance_smooth hv
  have hn : xNorm 6 w ≤ 1 := normalizedCovariance_xNorm hv
  obtain ⟨_, _, _, ρ, hρ, hJ⟩ :=
    continuation_selected_mixed_entrance A a w hw hn hd hChart
  let r := min d ρ
  have hr : 0 < r := lt_min hd hρ
  have hsub : ball (0 : ℝ) r ⊆ ball 0 ρ := ball_subset_ball (min_le_right _ _)
  have hnear (s : ℝ) (hs : s ∈ ball (0 : ℝ) r) :
      xNorm 6 (A.y a + s • w - A.y a) < d := by
    rw [add_comm (A.y a), add_sub_cancel_right, xNorm_smul s (hw 6)]
    have hs' : |s| < r := by simpa only [mem_ball, Real.dist_eq, sub_zero] using hs
    exact ((mul_le_mul_of_nonneg_left hn (abs_nonneg s)).trans_lt
      (by simpa only [mul_one] using hs')).trans_le (min_le_left _ _)
  have hJ' (q : AuxiliarySlot) : ContDiffOn ℝ 4 (fun p : ℝ × Space3 =>
      auxiliarySlot (A.solve a (A.y a + p.1 • w)) q p.2)
      (ball 0 r ×ˢ (univ : Set Space3)) :=
    ((hJ q).of_le (by simp)).mono (prod_mono hsub Subset.rfl)
  obtain ⟨M, hM, hjet⟩ :=
    onBranch_ADMValue_timeJets_bounded hChart hy hw hn isOpen_ball hnear hJ'
  obtain ⟨R, m, hm, hvalue⟩ := continuation_centre_value_margin A a
  have hzero : packet (A.y a) (normalizedCovariance v) 0 = A.y a := by simp [packet]
  apply onBranch_dominatedMassRay_of_valueJets hChart hd hy hv hr hm hM hJ' (R := R)
  exact ⟨fun x => by simpa only [hzero, hChart.1] using hvalue x, hjet⟩

/-- One calibration branch at each compact entrance date uses the
actual selected solve and computes the true action Hessian on every
smooth energy direction, with the existing chart radius and envelope. -/
theorem continuation_selected_mixed_calibration
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) {K : Set ℝ} (hK : IsCompact K) :
    ∃ d > 0, ∃ B : ℕ → ℝ, ∀ a ∈ K,
      Canonical.BH.onBranch (A.y a) (A.a a) 6 d B (A.solve a) ∧
      ∃ M : Branch (A.y a) (A.a a), M.lift = A.solve a ∧
        ∀ v, Amplitude v → SmoothEnergy (toEnergy units v) →
          M.hessian v = ∫ x, deriv (deriv (massRayDensity (A.y a) (A.solve a) v · x)) 0 := by
  apply continuation_calibration_of_dominated_mass A hK
  obtain ⟨I, _, _, hKI, _, _, _, d, hd, _, _, _, ⟨B, hB⟩, _⟩ := A.moves K hK
  intro a ha v _ hv
  exact continuation_selected_mixed_dominatedMassRay A a hv hd (hB a (hKI ha))

end QG.Scalar.Geometry.Dirichlet
