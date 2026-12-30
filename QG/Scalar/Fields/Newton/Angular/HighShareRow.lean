import QG.Scalar.Fields.Newton.Angular.HighSharePair
import QG.Scalar.Fields.Newton.Angular.HighShareProfile
import QG.Scalar.Fields.Newton.Angular.HighShareMaskLimit
import QG.Scalar.Fields.Newton.Angular.HighShareAngular

/-! The full signed gradient on a live, capped clock subsequence.
Both copies, the soft cut and the angular error use one aperture. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Scattering QG.Scalar.Laboratory Geometry.Dirichlet Canonical.CellRegion Canonical.RadialDelay
open private strongFree from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinGradientChain
open private strongFree_weakNorm from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinDensityJets
open private weakHilbert weakNorm from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear
open Boson Recognition
open QG.Scalar.Integration.RegisteredContinuation (ChosenTrial)
open private trialOrderedHeight from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedWick

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 3800000

private abbrev E := ↥freeSpace
open private softAngle from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialMultiplier

variable {c : Constants} {A : CollisionData} (S : RadialRegistration.Selection c A)
    {bits : ℕ → ℕ} {ℓ : ℕ → ℝ} {C₀ : ℝ} (trial : ChosenTrial S.fit completedSectors bits ℓ C₀)
    (ha : S.blocks.a ≤ highFlightCap c) (hWide : ∀ᶠ j in atTop, highConeFloor c j ≤ ℓ j)
    {L ρ : ℕ → ℝ} {i : ℕ → ℕ} (hL : ∀ n, 0 < L n) (hit : Tendsto i atTop atTop)
    (hi : ∀ n, S.blocks.trialPower ≤ i n)
    (hs : ∀ n, 1 ≤ L n / scale (i n))
    (hCap : ∀ n, L n / scale (i n) ≤ (4*c.length^2/c.mass/(S.blocks.a/8)) *
      (S.design.windows.stage (scale (i n)):ℝ)^2)
    (hℓ : ∀ n, L n / scale (i n) ≤ ℓ (S.design.windows.stage (scale (i n))))
    {v : ℕ → E} {x : E} (hv : Tendsto v atTop (𝓝 x))
    (hρ : ∀ᶠ n in atTop, ρ n ≠ 0) (ht : Tendsto ρ atTop (𝓝 0))
    {σ : ℝ} (hσ₀ : 0 < σ) (hσ : Tendsto (fun n => L n / scale (i n) * (ρ n)^2) atTop (𝓝 σ))
    (hShell : ∀ᶠ n in atTop, L n / scale (i n) * strongFree (ρ n • v n) ≤ 2*(c.mass*S.blocks.a))
    (hAngular : HighTrialAngular S.design trial.stages)
    {n : ℕ → ℝ} (hn : Tendsto n atTop atTop)
    (hStage : ∀ᶠ m in atTop, n m ≤ (S.design.windows.stage (scale (i m)):ℝ) ∧
      (S.design.windows.stage (scale (i m)):ℝ) ≤ 2 * n m)

include ha hWide hit hi hs hCap hℓ hv hρ ht hσ₀ hσ hShell hAngular hn hStage

/-- The single-row limit retains the derivative of its partition
coefficient. It cancels only after summing the actual live list. -/
theorem high_share_row (hMin : c.mass * S.blocks.a / 2 ≤ σ * strongFree x)
    {u : ℝ} (hu : Tendsto (fun m => Real.log ((ρ m)^2) / Real.log (n m)) atTop (𝓝 u)) :
    Tendsto (fun m => weakHilbert ((ρ m ^ 2)⁻¹ • newtonGradient
      (highTrialRow S.design trial.stages (hL m) (i m)) (ρ m • v m))) atTop
      (𝓝 (weakHilbert (Real.sin (softAngle (Real.smoothTransition (4 * u + 2)))^2 •
        newtonDyadGradient c S.blocks.a σ (strongFree x) (highCubic c x) x (highQuadratic c x)))) := by
  let j m := S.design.windows.stage (scale (i m))
  let hj m : trial.stages.first ≤ j m := (trial.stages.onset (i m) (hi m)).choose
  let W m := trial.stages.words ⟨j m,hj m⟩
  let pair m := highPhysicalPair S.design S.fit.region.profiles S.blocks.a (i m) (hL m)
    (trial.stages.start.trans (hj m)) (trial.stages.lower _ (hj m)) (trial.stages.upper _ (hj m))
    (trial.stages.widths _ (hj m)) (W m).saturation (W m).slack
  let P := trial.stages
  let F := S.fit.region.profiles
  let s m := L m / scale (i m)
  let g m := highAngularRow S.design F S.blocks.a (i m) (hL m) (P.start.trans (hj m))
    (P.lower _ (hj m)) (P.upper _ (hj m)) (P.widths _ (hj m)) (W m).saturation
  let V m := highTrialRow S.design P (hL m) (i m)
  let mask m (y : E) := highSoftMask S.blocks.a
    (fun k => highPhaseActivation S.design F (i m) (hL m) k.succ y)
  let K := 4*c.length^2/c.mass/(S.blocks.a/8)
  have hk := planck_pos c
  have hl : 0 < c.length := Real.sqrt_pos_of_pos (mul_pos c.gravity c.quantum)
  have hA := S.blocks.a_pos
  have hK : 0 < K := by dsimp only [K]; positivity
  have hjt : Tendsto j atTop atTop := S.design.windows.unbounded.comp
    ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).comp hit)
  have hMask := high_share_mask_limit S.design F i hL hA hσ₀ hMin hn hStage
    (K := K) (.of_forall fun m => ⟨hs m,hCap m⟩) hρ hu hσ hv
  have hPair := high_share_pair S trial ha hWide hL hit hi hs hCap hℓ hv hρ ht hσ₀ hσ hShell
  have hPhase := high_phase_row S.design P trial.width (high_flight_size ha)
    (min_le_right _ _) (min_le_left _ _)
  have hZero := high_share_angular_zero c hjt hρ ht hK hσ₀ hσ (.of_forall hCap) hv (g := g)
    (by
      filter_upwards [hit.eventually hPhase] with m hm
      obtain ⟨_,_,_,_,_,_,_,_,hCorr,_⟩ := hm (hL m) (hs m)
      obtain ⟨N,_,hN⟩ := (hAngular ⟨j m,hj m⟩).2.2
      refine ⟨hCorr.1.1,hCorr.1.2.1,N,?_⟩
      exact (hN S.design F (congrArg Profiles.step P.profiles) (congrArg Profiles.turn P.profiles)
        (congrArg Profiles.lambda P.profiles) (i m) rfl (hL m) (hCap m)).2)
  refine high_share_profile c S.blocks.a hv hσ₀ hσ hρ
    (pair := pair) (mask := mask) (angular := fun m z => highAngularFactor c (j m) * g m z)
    (V := V) hPair hMask hZero ?_ ?_
  · obtain ⟨_,_,_,_,hPrice⟩ := high_trial_estimate S.design P trial.controls
      trial.positive (high_flight_size ha) trial.width
      (((high_cone_dilation c _).and hWide).mono fun _ h => h.1.trans h.2) hAngular
      (le_rfl : 6 ≤ 6)
    exact (hit.eventually hPrice).mono fun m hm => (hm (hL m) (hs m)).1.1
  · have hSmall := (ht.smul hv).norm.eventually_lt_const
      (by simpa only [zero_smul,norm_zero] using (high_phase_plateau c hA).choose_spec.1 :
        ‖(0:ℝ) • x‖ < (high_phase_plateau c hA).choose)
    filter_upwards [hSmall] with m hm
    have h := (high_physical_split S.design F hA (i m) (hL m)
      (P.start.trans (hj m)) (P.lower _ (hj m)) (P.upper _ (hj m)) (P.widths _ (hj m))
      (W m).saturation (W m).slack (F.epsilon_pos _) (hAngular ⟨j m,hj m⟩)
      (ρ m • v m) hm).1
    filter_upwards [h] with z hz
    dsimp only [V]
    rw [high_trial_row_eq S.design P (hL m) (hi m) (hj m)]
    refine hz.trans ?_
    change newtonMassCut c S.blocks.a (s m * strongFree z) *
      (scale (i m) / L m * mask m z * pair m z) +
      newtonMassCut c S.blocks.a (s m * strongFree z) *
        (scale (i m) / L m * highAngularFactor c (j m) * g m z) =
      newtonMassCut c S.blocks.a (s m * strongFree z) *
        ((L m / scale (i m))⁻¹ * (mask m z * pair m z + highAngularFactor c (j m) * g m z))
    rw [inv_div]
    ring

end QG.Scalar.Fields
