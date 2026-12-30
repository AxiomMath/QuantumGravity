import QG.Scalar.Fields.Newton.Angular.HighShareDyad
import QG.Scalar.Fields.Newton.Evolution.HighLiveRaw

/-! Consistency on the actual live bank at a moving clamped date.
The bank is selected at the incident energy, before choosing the date. -/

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
open QG.Scalar.Dynamics.Radiation
open private highStrongFree_smul from QG.Scalar.Fields.Newton.Angular.HighShareDensity
open private strongFree_hasFDerivAt from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinGradientChain

variable {c : Constants} {A : CollisionData} (S : RadialRegistration.Selection c A)
    {bits : ℕ → ℕ} {ℓ : ℕ → ℝ} {C₀ : ℝ} (trial : ChosenTrial S.fit completedSectors bits ℓ C₀)
    (ha : S.blocks.a ≤ highFlightCap c) (hWide : ∀ᶠ j in atTop, highConeFloor c j ≤ ℓ j)
    (hAngular : HighTrialAngular S.design trial.stages)
    (hW : TrialOnsets S.design.windows)
    {L ρ : ℕ → ℝ} {w : ℕ → Amp} {B : ℕ → Finset ℕ}
    (hTop : Tendsto L atTop atTop)
    (hSmall : Tendsto (fun n => xNorm 0 (toEnergy c (w n))) atTop (𝓝 0))
    (hFloor : ∀ᶠ n in atTop, let e := xNorm 0 (toEnergy c (w n))^2
      (broadShareStage S.design.windows (L n))^(-6:ℝ) < e ∧ L n^(99/100:ℝ) ≤ L n*e)
    (hLive : ∀ᶠ n in atTop, HighLive (c.mass*S.blocks.a)
      (L n*xNorm 0 (toEnergy c (w n))^2) (B n))
    {v : ℕ → E} {x : E} (hx : 0 < weakNorm x) (hv : Tendsto v atTop (𝓝 x))
    (hρ : ∀ᶠ n in atTop, ρ n ≠ 0) (ht : Tendsto ρ atTop (𝓝 0))
    (hCollar : ∀ᶠ n in atTop, let d := L n*xNorm 0 (toEnergy c (w n))^2
      L n * strongFree (ρ n • v n) ∈ Icc (31/32*d) (33/32*d))
    {δ : ℝ} (hδ : 0 < δ)

include ha hWide hAngular hW hTop hSmall hFloor hLive hx hv hρ ht hCollar hδ

/-- The estimate is uniform over the live dyads, even when a support
boundary is crossed as the date varies. -/
theorem high_share_rows {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ hl : 0 < L n, ∀ i ∈ B n,
      let V := highTrialRow S.design trial.stages hl i
      NewtonKernelPair V ∧
        highShareRowError c S.design.windows δ S.blocks.a (L n) (ρ n) i V (v n) x ≤ ε := by
  let a := c.mass*S.blocks.a
  have ha₀ : 0 < a := trial.bounds.scale_pos
  have he : Tendsto (fun n => xNorm 0 (toEnergy c (w n))^2) atTop (𝓝 0) := by
    simpa only [zero_pow (by decide : 2 ≠ 0)] using hSmall.pow 2
  have hScales (k : ℕ) :
      ∀ᶠ n in atTop, ∀ i ∈ B n, k ≤ i ∧ 1 ≤ L n / scale i := by
    filter_upwards [hTop.eventually (high_live_scales ha₀ k), hFloor, hLive,
      he.eventually_le_const (show 0 < a/4 by positivity)] with n h hf hB hE
    exact h hE hf.2 hB
  obtain ⟨_,_,_,_,hPrice⟩ := high_trial_estimate S.design trial.stages trial.controls
    trial.positive (high_flight_size ha) trial.width
    (((high_cone_dilation c _).and hWide).mono fun _ h => h.1.trans h.2) hAngular
    (le_rfl : 6 ≤ 6)
  obtain ⟨k,hk⟩ := eventually_atTop.mp hPrice
  by_contra hFail
  obtain ⟨φ,hφ,hBad⟩ := extraction_of_frequently_atTop
    ((not_eventually.mp hFail).and_eventually (hScales (max k S.blocks.trialPower)))
  have hφt := hφ.tendsto_atTop
  have hChoice (m : ℕ) : ∃ hl : 0 < L (φ m), ∃ i ∈ B (φ m),
      ε < highShareRowError c S.design.windows δ S.blocks.a (L (φ m)) (ρ (φ m)) i
        (highTrialRow S.design trial.stages hl i) (v (φ m)) x := by
    by_contra! h
    apply (hBad m).1
    intro hl i hi
    obtain ⟨hki,hs⟩ := (hBad m).2 i hi
    exact ⟨(hk i ((le_max_left _ _).trans hki) hl hs).1.1,h hl i hi⟩
  choose hl i hB hErr using hChoice
  have hIndex (m : ℕ) := (hBad m).2 (i m) (hB m)
  have hit : Tendsto i atTop atTop := tendsto_atTop.2 fun N =>
    (hφt.eventually (hScales N)).mono fun m h => (h (i m) (hB m)).1
  have hNear := high_orbit_scale S (x := w ∘ φ) (B := B ∘ φ) (i := i)
    hW (hTop.comp hφt) (hφt.eventually hFloor)
    ((hφt.eventually hLive).mono fun m h => ⟨h,hB m⟩)
    (hφt.eventually (he.eventually_le_const (by norm_num : (0:ℝ) < 2)))
  have hShell : ∀ᶠ m in atTop, L (φ m) / scale (i m) *
      strongFree (ρ (φ m) • v (φ m)) ∈ Icc (a/2) (2*a) := by
    filter_upwards [hNear,hφt.eventually hCollar] with m hN hC
    have hr : 0 < scale (i m) := by unfold scale; positivity
    have h := hN.2 _ hC
    change L (φ m) * strongFree (ρ (φ m) • v (φ m)) / 2 ≤ a * scale (i m) ∧
      a * scale (i m) ≤ 2 * (L (φ m) * strongFree (ρ (φ m) • v (φ m))) at h
    rw [div_mul_eq_mul_div]
    exact ⟨(le_div_iff₀ hr).mpr (by linarith only [h.2]),
      (div_le_iff₀ hr).mpr (by linarith only [h.1])⟩
  obtain ⟨m,hm⟩ := high_share_dyad S trial ha hWide hAngular (L := L ∘ φ)
    (ρ := ρ ∘ φ) (i := i) hl (hTop.comp hφt) hit
    (fun m => (le_max_right _ _).trans (hIndex m).1) (fun m => (hIndex m).2)
    (hNear.mono fun _ h => h.1) (hv.comp hφt) (hφt.eventually hρ) (ht.comp hφt)
    hδ hx hShell hε
  exact (hErr m).not_ge hm

end QG.Scalar.Fields
