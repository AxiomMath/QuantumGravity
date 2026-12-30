import QG.Scalar.Dynamics.Radiation.Trials.BroadArcGuard
import QG.Scalar.Dynamics.Radiation.LocalEvolution.BroadVisibleMiddle
import QG.Scalar.Laboratory.Newton.Localizers.NewtonColourInterval

/-! The opening arc keeps the middle projection tests at the entrance meeting scale. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Fields Scattering Einstein Recognition QG.Spectral
open QG.Scalar.Integration.RegisteredSplitting (Scheduled)
open Canonical.RadialDelay (Windows)
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSubtraction (middle)
open QG.Scalar.Laboratory (NewtonHitSupport newtonColourBand)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000

/-- A selected signed date on each opening arc preserves the entry and the frequency lower bound. -/
theorem broad_arc_entry {c : Constants} {W : Windows} {N j₀ : ℕ}
    {C : WickVertexCubeFamily N} {w : SplittingWindows N c} {δ a A : ℝ}
    {j : ℕ → ℕ} {z : Bool} {L b : ℕ → ℝ} {x : ℕ → Amp} {f : ℕ → ℝ → Amp}
    (h : OpeningArc C w δ a j z L x f) (hw : Scheduled W j₀ w) (hδ : 0 < δ) (ha : 0 < a)
    (hL : Tendsto L atTop atTop) (hA : 0 < A) (hj : ∀ᶠ n in atTop, r (j n) ≤ A*L n)
    (hx : BroadEntry c L b x) (hLarge : BroadFrequencyLarge W L x)
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) {t : ℕ → ℝ} (ht : ∀ n, t n ∈ Icc (-1:ℝ) 1) :
    BroadEntry c (L ∘ φ) (b ∘ φ) (fun n => f (φ n) (t n)) ∧
      BroadFrequencyLarge W (L ∘ φ) (fun n => f (φ n) (t n)) := by
  refine ⟨⟨h.input hx.input hφ ht, h.intervals hw hL hx.intervals hφ ht⟩, ?_⟩
  intro K hK
  filter_upwards [hφ.eventually (hLarge (4*K) (mul_pos (by norm_num) hK)),
    hφ.eventually (broad_arc_guard h hw hδ ha hL hA hj zero_lt_one)] with n hStart hGuard
  apply lt_of_mul_lt_mul_left _ (by norm_num : (0:ℝ) ≤ 4)
  calc
    4*(K*(W.stage ((L ∘ φ) n^5):ℝ)^(-(23/32):ℝ)) =
        (4*K)*(W.stage (L (φ n)^5):ℝ)^(-(23/32):ℝ) := by simp only [Function.comp_apply]; ring
    _ < normAmp (weightAmp (fun k => ‖k‖) (x (φ n)))^2 := hStart
    _ ≤ 4*normAmp (weightAmp (fun k => ‖k‖) (f (φ n) (t n)))^2 := (hGuard (t n) (ht n)).1

/-- At every selected date the approximate laboratory vector retains the middle tests
at the entrance meeting dyad and lies in the entrance colour energy band. -/
theorem BroadInputs.arc_middle {c : Constants} {W : Windows} {N j₀ : ℕ}
    {C : WickVertexCubeFamily N} {w : SplittingWindows N c} {δ a A : ℝ}
    {j : ℕ → ℕ} {sign : Bool} {L b R D : ℕ → ℝ}
    {x : ℕ → Amp} {f : ℕ → ℝ → Amp} {v : ℕ → completedHilbert.E}
    (hInputs : BroadInputs (base c) L R D v) (hArc : OpeningArc C w δ a j sign L x f)
    (hw : Scheduled W j₀ w) (hδ : 0 < δ) (ha : 0 < a) (hL : Tendsto L atTop atTop)
    (hA : 0 < A) (hj : ∀ᶠ n in atTop, r (j n) ≤ A*L n)
    (hb : Tendsto b atTop (𝓝 0)) (hx : BroadEntry c L b x)
    (hW : TrialOnsets W) (hLarge : BroadFrequencyLarge W L x)
    (hd : ∀ᶠ n in atTop, let d := L n*xNorm 0 (toEnergy c (x n))^2
      L n^(99/100:ℝ)/2 ≤ d ∧ d ≤ 3*L n/2)
    {t : ℕ → ℝ} (ht : ∀ n, t n ∈ Icc (-1:ℝ) 1)
    (first : ℕ) {p : ℝ} (hp : 0 < p) :
    ∀ᶠ n in atTop,
      let u : completedHilbert.E :=
        pulseLabFrame (base c) completedSectors (L n)
          (broadFrameLabel c L (fun i => f i (t i)) n) (v n)
      let d := L n*xNorm 0 (toEnergy c (x n))^2
      ∀ date, d/6 ≤ c.mass*r date → c.mass*r date ≤ 6*d →
      let stage := fun i => W.stage (r i)
      ∃ z : completedHilbert.E, ‖u-z‖ ≤ L n^(-p)*D n ∧ ‖z‖ ≤ D n ∧
        BroadHighCap (base c) ((L n)^(1/100:ℝ)/L n) ((L n)^(1/100:ℝ)*R n/L n) z ∧
        (∀ m, ∀ᵐ k ∂volume, completedSectors.wave m z k ≠ 0 →
          (freeTotal c.hbar k).1 ∈ newtonColourBand d 1 ∧
          (∀ i, c.hbar*‖k i‖ ≤ L n^(-(57/100):ℝ))) ∧
        outerSubtractionProjection completedSectors c first (r date) ((stage date:ℝ)^(-3/4:ℝ)) z = z ∧
        middle c first stage date z = z ∧ NewtonHitSupport c date z := by
  let g (n : ℕ) := f n (t n)
  let d (n : ℕ) := L n*xNorm 0 (toEnergy c (x n))^2
  let d' (n : ℕ) := L n*xNorm 0 (toEnergy c (g n))^2
  have hCarry : BroadEntry c L b g ∧ BroadFrequencyLarge W L g := by
    simpa only [Function.comp_id, id_eq] using
      (broad_arc_entry hArc hw hδ ha hL hA hj hx hLarge (φ := id) tendsto_id ht)
  have hCenters : ∀ᶠ n in atTop, |d' n-d n| ≤ d n/4000 ∧
      3*d n/4 ≤ d' n ∧ d' n ≤ 4*d n/3 ∧
      L n^(99/100:ℝ)/4 ≤ d' n ∧ d' n ≤ 2*L n := by
    filter_upwards [hL.eventually_ge_atTop 1, hd,
      broad_arc_guard hArc hw hδ ha hL hA hj (by norm_num : (0:ℝ) < 1/4000)]
      with n hn hd hGuard
    have hL₀ := zero_le_one.trans hn
    have hD : 0 ≤ d n := mul_nonneg hL₀ (sq_nonneg _)
    have hDrift : |d' n-d n| ≤ d n/4000 := calc
      _ = L n*|xNorm 0 (toEnergy c (g n))^2 - xNorm 0 (toEnergy c (x n))^2| := by
        dsimp only [d, d']
        rw [← mul_sub, abs_mul, abs_of_nonneg hL₀]
      _ ≤ L n*((1/4000:ℝ)*xNorm 0 (toEnergy c (x n))^2) :=
        mul_le_mul_of_nonneg_left (hGuard (t n) (ht n)).2 hL₀
      _ = _ := by dsimp only [d]; ring
    obtain ⟨hLo, hHi⟩ := abs_le.mp hDrift
    have h₁ : 3*d n/4 ≤ d' n := by linarith only [hD, hLo]
    have h₂ : d' n ≤ 4*d n/3 := by linarith only [hD, hHi]
    exact ⟨hDrift, h₁, h₂, by linarith only [hd.1, h₁, hD], by linarith only [hd.2, h₂]⟩
  have hMoving := hInputs.visible_middle hL hb hCarry.1 hW hCarry.2
    (hCenters.mono fun _ hn => hn.2.2.2) first hp
  have hAbsorb : ∀ᶠ n in atTop, 4000 ≤ L n^(9/100:ℝ) :=
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 9/100)).comp hL).eventually_ge_atTop 4000
  filter_upwards [hL.eventually_ge_atTop 1, hd, hCenters, hMoving, hAbsorb]
    with n hn hd hCenters hMoving hAbs
  intro u _ date hLow hHigh stage
  change d n/6 ≤ c.mass*r date at hLow
  change c.mass*r date ≤ 6*d n at hHigh
  obtain ⟨hDrift, hLo, hHi, _, _⟩ := hCenters
  have hLow' : d' n/8 ≤ c.mass*r date := by linarith only [hLow, hHi]
  have hHigh' : c.mass*r date ≤ 8*d' n := by linarith only [hHigh, hLo]
  obtain ⟨z, hz, hzD, hCap, hShell, hOuter, hMid, hHit⟩ := hMoving date hLow' hHigh'
  have hL₀ := zero_lt_one.trans_le hn
  have hWidth : L n^(9/10:ℝ) ≤ d n/2000 := by
    have hRise : 4000*L n^(9/10:ℝ) ≤ L n^(99/100:ℝ) := calc
      _ ≤ L n^(9/100:ℝ)*L n^(9/10:ℝ) := mul_le_mul_of_nonneg_right hAbs (by positivity)
      _ = _ := by rw [← Real.rpow_add hL₀]; norm_num
    linarith only [hRise, hd.1]
  have hD : 0 ≤ d n := mul_nonneg hL₀.le (sq_nonneg _)
  have hBand : Icc (d' n-L n^(9/10:ℝ)) (d' n+L n^(9/10:ℝ)) ⊆ newtonColourBand (d n) 1 := by
    obtain ⟨hLo, hHi⟩ := abs_le.mp hDrift
    intro e he
    change e ∈ Icc (d n-1*(d n/1000)) (d n+1*(d n/1000))
    exact ⟨by linarith only [he.1, hLo, hWidth, hD], by linarith only [he.2, hHi, hWidth, hD]⟩
  refine ⟨z, hz, hzD, hCap, ?_, hOuter, hMid, hHit⟩
  intro m
  filter_upwards [hShell m] with k hk hNonzero
  exact ⟨hBand (hk hNonzero).1, (hk hNonzero).2⟩

end QG.Scalar.Dynamics.Radiation
