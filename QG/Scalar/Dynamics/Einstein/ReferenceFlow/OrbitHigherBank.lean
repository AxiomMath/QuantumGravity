import QG.Scalar.Dynamics.Einstein.ReferenceFlow.OrbitHigherPair
import QG.Scalar.Dynamics.Einstein.ReferenceFlow.OrbitHigherSum
import QG.Scalar.Dynamics.Einstein.ReferenceFlow.OrbitHigherUniform

/-! `sp:II:dy:fit-theorem`. Uniform mixed weak jets along the tracked signed arc of the
selected physical bank. -/

noncomputable section

open Filter Set
open scoped Topology ContDiff

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Scattering QG.Scalar.Laboratory Geometry.Dirichlet
open Canonical.CellRegion (scale)
open QG.Scalar.Integration.RegisteredContinuation (ChosenTrial)
open QG.Scalar.Geometry (lower_X)
open private weakNorm from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear
open private strongFree from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinGradientChain
open private directional_const from QG.Scalar.Fields.Newton.Angular.HighDirectionalHeight

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

private abbrev E := ↥freeSpace

/-- The order can be chosen after the radius and the solution.
The price depends on that order and the limiting positive mass. -/
theorem orbit_higher_bank (c : Constants) :
    ∃ a₀ > (0:ℝ), ∀ {A : CollisionData} (S : RadialRegistration.Selection c A)
      {b : ℕ → ℕ} {ℓ : ℕ → ℝ} {C₀ : ℝ} (trial : ChosenTrial S.fit completedSectors b ℓ C₀),
      S.blocks.a ≤ a₀ →
    ∀ {r T : ℝ} {u : Amp} {q : ℝ → Amp}, OrbitReference c S.blocks.a r T u q →
      0 < r → r ≤ 1 → r ≤ newtonPhaseRadius c S.blocks.a →
    ∀ {L e : ℕ → ℝ} {B : ℕ → Finset ℕ}, Tendsto L atTop atTop → ∀ (hl : ∀ n, 0 < L n),
      Tendsto e atTop (𝓝 (normAmp (newtonStrongCentre c u)^2)) →
      (∀ᶠ n in atTop, HighLive (c.mass*S.blocks.a) (L n*e n) (B n)) →
    let f := fun n => highTrialRow S.design trial.stages (hl n)
    (∀ᶠ n in atTop, ∀ i ∈ B n, ContDiff ℝ ∞ (f n i)) →
    ∀ {y : ℕ → ℝ → Amp},
      (∀ᶠ n in atTop, ∀ s, |s| ≤ T → SmoothEnergy (y n s) ∧ xNorm 6 (y n s) ≤ r/2) →
      (∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ s, |s| ≤ T → normAmp (y n s - q s) ≤ ε) →
    ∀ k : ℕ, ∃ C ≥ (0:ℝ), ∀ᶠ n in atTop, ∀ s, |s| ≤ T → ∀ v w,
      NewtonJets k (newtonPoint (y n s))
        (fun z => fderiv ℝ (fderiv ℝ (fun p => ∑ i ∈ B n, f n i p)) z v w)
        (C*weakNorm v*weakNorm w) := by
  obtain ⟨a₀,ha₀,price⟩ := orbit_higher_pair c
  refine ⟨a₀,ha₀,?_⟩
  intro A S b ℓ C₀ trial ha r T u q ref hr hUnit hRadius L e B hL hl he hLive f hSmooth y hSize hTrack
  let g := fun n => orbitHigherBare S.design trial.stages (hl n)
  have hm := mul_pos (planck_pos c) S.blocks.a_pos
  obtain ⟨_,_,late⟩ := orbit_reference_live ref S.blocks.a_pos hRadius hL hl he
  have hLate : ∀ᶠ n in atTop, ∀ i ∈ B n, S.blocks.trialPower ≤ i := by
    filter_upwards [hLive,late S.blocks.trialPower] with n hB hn i hi
    exact ((hn.2 _ hB 0 (abs_zero.le.trans ref.orbit.time)).2.2.2 i hi).1
  obtain ⟨R,hR,germ⟩ := orbit_higher_uniform S.design S.fit.region.profiles ref
    S.blocks.a_pos hRadius hL hl he hLive hSize hTrack (f := f) (g := g)
    (hLate.mono fun n hn i hi => orbit_higher_agree S.design trial.stages (hl n) (hn i hi))
  intro k
  obtain ⟨d,hd,C,hC,hTest⟩ := price S trial ha hR k
  obtain ⟨N,hN⟩ := eventually_atTop.mp hTest
  refine ⟨2*C,by positivity,?_⟩
  filter_upwards [hLive,hSmooth,hSize,germ N,hLate] with n hB smooth size hG onsets
  intro s hs
  let z := newtonPoint (y n s)
  have hz : ‖z‖ ≤ r := (newton_point_norm_le ((size s hs).1 2)).trans
    ((lower_X (by decide : 2 ≤ 6) ((size s hs).1 6)).2.trans
      ((size s hs).2.trans (half_le_self hr.le)))
  refine orbit_higher_sum hC.le _ (hB.card hm) (f n) ?_
  intro i hi
  obtain ⟨hI,hScale,hEq⟩ := hG i hi
  have hRow : HighDirectionalJets k z (ContinuousLinearMap.id ℝ E) d (f n i) C := by
    by_cases hMass : L n/scale i * strongFree z ≤ 2*(c.mass*S.blocks.a)
    · have hPair := hN i hI (hl n) hScale z (hz.trans hUnit) (hz.trans hRadius) hMass
      exact hPair.congr_of_eventuallyEq (hEq s hs).symm (smooth i hi)
    have hZero := high_directional_profile_zero c S.blocks.a_pos (L n/scale i) z
      (fun h => hMass h.2)
    have hV : f n i =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [hZero] with p hp
      dsimp only [f]
      rw [high_trial_row_eq S.design trial.stages (hl n) (onsets i hi)
        (trial.stages.onset i (onsets i hi)).choose]
      dsimp only [highPhysicalRow]
      change movingOrderedWaitTaylorMassProfile c S.blocks.a (L n / scale i * strongFree p)^2 = 0 at hp
      erw [hp,zero_mul]
    have hConst := directional_const (k := k) (u := z) (T := ContinuousLinearMap.id ℝ E) (d := d) 0
    exact (hConst.mono (abs_zero.le.trans hC.le)).congr_of_eventuallyEq hV.symm (smooth i hi)
  exact ⟨hRow.smooth,fun v w hv hw => hRow.second v w (hv.trans hd) (hw.trans hd)⟩

end QG.Scalar.Dynamics.Einstein
