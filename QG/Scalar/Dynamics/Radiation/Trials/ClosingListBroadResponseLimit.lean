import QG.Scalar.Dynamics.Radiation.Trials.BroadResponseSource
import QG.Scalar.Dynamics.Radiation.Trials.ClosingListBroadResponseSolved
import QG.Scalar.Dynamics.Radiation.Trials.SharpBroadResponseDates

/-! The solved response limit with the scale-dependent drift. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Fields Canonical.BH.RegularFlow
open QG.Scalar.Laboratory (newtonPoint newton_energy_label)
open private weakNorm from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear

set_option autoImplicit false

theorem broad_response_limit {c : Constants} {X : Realized c} (e : Canonical.Background X)
    {u : Amp} (hu : Amplitude u) (hw : ∀ m, Amplitude (weightAmp (labelWeight m) u))
    {T : ℝ} {L b : ℕ → ℝ} {x : ℕ → Amp} {y : ℕ → ℝ → Amp} {grad : ℕ → Amp → Amp}
    {W : Canonical.RadialDelay.Windows} {δ a : ℝ} (hs : SmallSignal L b)
    (h : ∀ᶠ n in atTop, solves 2 (grad n) (toEnergy c (x n)) (y n) (|T|+1))
    (hg : ∀ᶠ n in atTop, ∀ s ∈ uIcc (0:ℝ) T, ScalarModel.X 2 (grad n (y n s)))
    (hB : ∃ C ≥ (0:ℝ), ∀ᶠ n in atTop, ∀ s ∈ uIcc (0:ℝ) T,
      ScalarModel.X 2 (grad n (y n s) - y n s) ∧ xNorm 2 (grad n (y n s) - y n s) ≤ C * (b n)^2)
    (hWeak : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ s : ℕ → ℝ, (∀ n, s n ∈ uIcc (0:ℝ) T) →
      ∀ t ∈ uIcc (0:ℝ) T, Tendsto s atTop (𝓝 t) →
        Tendsto (fun n => weakNorm (((b (φ n))^2)⁻¹ •
          newtonPoint (grad (φ n) (y (φ n) (s n)) - y (φ n) (s n)) -
          (1 - broadShare W δ a (L (φ n)) (b (φ n))) •
            broadResponseJet c (newtonPoint (freeFlight t (toEnergy c u))))) atTop (𝓝 0)) :
    Tendsto (fun n =>
      coordinates 0 (toEnergy c (((b n)^2)⁻¹ • (toAmp c (y n T) - freeFlight T (x n)))) -
        (1 - broadShare W δ a (L n) (b n)) •
          (responseFlightSource (X := X) e u T - responseDriftPart c (L n) u T)) atTop (𝓝 0) := by
  let share (n : ℕ) := 1 - broadShare W δ a (L n) (b n)
  let profile (s : ℝ) := broadResponseJet c (newtonPoint (freeFlight s (toEnergy c u)))
  let J := ∫ s in (0 : ℝ)..T, flightSpeed (T-s) (profile s : Phase)
  let source (n : ℕ) := responseFlightSource (X := X) e u T - responseDriftPart c (L n) u T
  let increment (n : ℕ) :=
    coordinates 0 (toEnergy c (((b n)^2)⁻¹ • (toAmp c (y n T) - freeFlight T (x n))))
  have hShare (n : ℕ) : |share n| ≤ 1 := by
    have hUnit := broad_share_unit W δ a (L n) (b n)
    dsimp only [share]
    rw [abs_of_nonneg (sub_nonneg.mpr hUnit.2)]
    exact sub_le_self _ hUnit.1
  have hb : ∀ᶠ n in atTop, b n ≠ 0 := hs.2.eventually self_mem_nhdsWithin
  have huSmooth : SmoothEnergy (toEnergy c u) :=
    fun m => (newton_energy_label c m hu (hw (m + 1))).1
  have hProfile : Continuous profile := broad_response_continuous c huSmooth
  have hRotated := broad_response_dates (g := fun n s => grad n (y n s) - y n s)
    hProfile hShare hb hB hWeak
  have hSolved : Tendsto (fun n => increment n - share n • J) atTop (𝓝 0) :=
    broad_response_solved hProfile h hg hRotated
  have hSource : Tendsto source atTop (𝓝 J) := (broad_response_source e hu hw T).comp hs.1
  have hDiff : Tendsto (fun n => J - source n) atTop (𝓝 0) := by
    simpa only [sub_self] using (tendsto_const_nhds (x := J)).sub hSource
  have hCorrection : Tendsto (fun n => share n • (J - source n)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hUpper (n : ℕ) : ‖share n • (J - source n)‖ ≤ ‖J - source n‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) (hShare n)
    refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) (.of_forall hUpper) ?_
    simpa only [norm_zero] using hDiff.norm
  have hLimit := hSolved.add hCorrection
  rw [add_zero] at hLimit
  refine hLimit.congr fun n => ?_
  change increment n - share n • J + share n • (J - source n) =
    increment n - share n • source n
  rw [smul_sub]
  abel

end QG.Scalar.Dynamics.Radiation
