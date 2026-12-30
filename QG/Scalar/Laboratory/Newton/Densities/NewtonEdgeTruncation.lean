import QG.Scalar.Laboratory.Newton.Flow.NewtonPhysicalEdge
import QG.Scalar.Geometry.Flow.CommutatorBound

/-! The two installed center operators only use incoming frequencies
inside the support of the lower-edge taper. -/

noncomputable section

open MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Laboratory

open ScalarModel Fields Scattering Canonical.BH.RegularFlow
open Canonical.CellRegion Canonical.RadialDelay Canonical.CellFrame
open Geometry.Dirichlet
open private edgeTaper_zero from QG.Scalar.Fields.Newton.Angular.NewtonEdgeOperators
open private intensity localDensity from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinCenterJets

set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000

/-- A strict cutoff radius above the whole closed taper support leaves
the installed wave and localizer the same at every center. -/
theorem newton_edge_operator_truncation (c : Constants) (F : Profiles) (j : ℕ) (hj : 3 ≤ j)
    {q ℓ : ℝ} (hq : 1 ≤ q) (hℓ : 0 < ℓ) {N : ℕ}
    (hN : 2 * bandScale j ^ 16 / c.length < (N : ℝ)) {y : Amp} (hy : X 2 y) (b : Space3) :
    let T := newtonEdgeOperators c F j hj hq ℓ hℓ
    let u := trialStrongPoint (cutoff_order_bound N hy).1
    let v := trialStrongPoint hy
    T.wave b u = T.wave b v ∧ T.localize b u = T.localize b v := by
  intro T u v
  have hCut (k : Space3) (d : Component) :
      (trialThetaAtLowerEdge F j q (omega c 1 k) : ℂ) * energyCutoff N y k d =
        (trialThetaAtLowerEdge F j q (omega c 1 k) : ℂ) * y k d := by
    by_cases hk : k ∈ Metric.closedBall (0 : Space3) (2 * bandScale j ^ 16 / c.length)
    · have hk' : k ∈ Metric.ball (0 : Space3) (N : ℝ) :=
        mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hk).trans_lt hN)
      rw [energyCutoff, Set.indicator_of_mem hk']
    · have hZero : trialThetaAtLowerEdge F j q (omega c 1 k) = 0 :=
        edgeTaper_zero c F j hj hq k hk
      simp only [hZero, Complex.ofReal_zero, zero_mul]
  constructor
  · apply PiLp.ext
    intro d
    change (T.wave b (trialStrongPoint (cutoff_order_bound N hy).1)).ofLp d =
      (T.wave b (trialStrongPoint hy)).ofLp d
    rw [T.wave_apply b (cutoff_order_bound N hy).1 d, T.wave_apply b hy d]
    simp only [hCut]
  · obtain ⟨hLocalCut, hLocalCutEq, _⟩ := T.localize_apply b (cutoff_order_bound N hy).1
    obtain ⟨hLocal, hLocalEq, _⟩ := T.localize_apply b hy
    change T.localize b (trialStrongPoint (cutoff_order_bound N hy).1) =
      T.localize b (trialStrongPoint hy)
    rw [← hLocalCutEq, ← hLocalEq]
    apply Subtype.ext
    apply Canonical.SmallBranch.coordinates_congr hLocalCut hLocal
    exact Filter.Eventually.of_forall fun k => by
      funext d
      simp only [trialLocalizedWave, hCut]

/-- The center mass and both removal Grams are unchanged by a cutoff
beyond the registered taper support. The threshold is uniform in the edge. -/
theorem newton_physical_edge_truncation (c : Constants) (a : ℝ) {j : ℕ} (hj : 3 ≤ j)
    {b ℓ : ℝ} (hb : 0 < b) (hbj : b ≤ (j : ℝ) ^ 18) (hℓ : 0 < ℓ) {N : ℕ}
    (hN : 2 * bandScale j ^ 16 / c.length < (N : ℝ)) {y : Amp} (hy : X 2 y) :
    newtonPhysicalEdge c a hj hb hbj hℓ (trialStrongPoint (cutoff_order_bound N hy).1) =
      newtonPhysicalEdge c a hj hb hbj hℓ (trialStrongPoint hy) := by
  funext q
  by_cases hq : 1 ≤ q
  · simp only [newtonPhysicalEdge, dite_eq_left hq]
    set T := newtonEdgeOperators c trialProfiles j hj hq ℓ hℓ
    let u := trialStrongPoint (cutoff_order_bound N hy).1
    let v := trialStrongPoint hy
    have hWave (z : Space3) : T.wave z u = T.wave z v :=
      (newton_edge_operator_truncation c trialProfiles j hj hq hℓ hN hy z).1
    have hLocal (z : Space3) : T.localize z u = T.localize z v :=
      (newton_edge_operator_truncation c trialProfiles j hj hq hℓ hN hy z).2
    have hMass (n : ℕ) (β : ℝ) :
        trialEinsteinCenterMass T c n β u = trialEinsteinCenterMass T c n β v := by
      unfold trialEinsteinCenterMass
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun z => by
        simp only [trialEinsteinCenterIntegrand, intensity, localDensity, hWave z, hLocal z]
    have hGram {w : Space3 → ℝ} {M : ℝ} (hw : Measurable w) (hwC : ∀ k, |w k| ≤ M) :
        newtonCenterGram T hw hwC u = newtonCenterGram T hw hwC v := by
      unfold newtonCenterGram
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun z => by simp only [hWave z, hLocal z]
    rw [hMass, hGram, hGram]
  · simp only [newtonPhysicalEdge, dite_eq_right hq]

end QG.Scalar.Laboratory
