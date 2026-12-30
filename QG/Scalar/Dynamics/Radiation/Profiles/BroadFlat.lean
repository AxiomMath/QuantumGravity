import QG.Scalar.Dynamics.Radiation.Shares.ClosingListBroadFrequencyGrowth
import QG.Scalar.Dynamics.Radiation.Profiles.SharpBroadFlatRow
import QG.Scalar.Dynamics.Radiation.SoftModes.LargeBroadEntryFlight

/-! Small squared energies on the logarithmic plateau and
their effect on the Taylor polynomial of any near dyad. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Recognition Fields Scattering QG.Spectral
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting (Choice Scheduled)
open QG.Scalar.Integration.RegisteredNearby (NewtonRows)
open QG.Canonical.RadialDelay (Windows)

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {c : Constants} {N j₀ visible : ℕ} {η Ec δ a : ℝ} {W : Windows}
    {C : WickVertexCubeFamily N} {w : SplittingWindows N c} {Z : Choice c C 25 η j₀ W}
    {L R D b : ℕ → ℝ} {x y : ℕ → Amp} {j i : ℕ → ℕ}

set_option quotPrecheck false in
local notation "EnergyCore" => movingEnergyCore (completedSectors.fock c.hbar).energy
local notation "EndE" => Module.End ℂ EnergyCore

open private amplitude_congr from QG.Scalar.Fields.Returns.Laws.ScalarParity
open private amp_density_integral from QG.Scalar.Fields.Returns.Closing.RareReturnSingleRate
open private sq_weightAmp from QG.Scalar.Laboratory.Paths.PathLoads

/-- The squared momentum of the actual displacement controls both
occupation profiles and the dated mask, also for a cancelled launch. -/
structure BroadFlat (c : Constants) (W : Windows) (L : ℕ → ℝ) (y : ℕ → Amp) : Prop where
  square : Tendsto (fun n => responseCoherentSquareCenter (toAmp c (y n)) *
    Real.sqrt (1 + (W.stage ((L n)^5) : ℝ))) atTop (𝓝 0)
  weighted : ∀ᶠ n in atTop, Amplitude (weightAmp (fun k => ‖k‖) (toAmp c (y n)))

theorem BroadFlat.comp (h : BroadFlat c W L y) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    BroadFlat c W (L ∘ φ) (y ∘ φ) :=
  ⟨h.square.comp hφ,hφ.eventually h.weighted⟩

theorem BroadEntry.frequencyFlat (h : BroadEntry c L b x)
    (hsmall : Tendsto (fun n => normAmp (weightAmp (fun k => ‖k‖) (x n))^2 *
      Real.sqrt (1 + (W.stage ((L n)^5) : ℝ))) atTop (𝓝 0)) :
    BroadFlat c W L (fun n => toEnergy c (x n)) := by
  have hAmp (n : ℕ) := (broad_frequency_valid (h.input.valid n) (h.input.weighted n 1)).1
  refine ⟨hsmall.congr fun n => ?_,.of_forall fun n => ?_⟩
  · rw [broad_frequency_center (hAmp n)]
  · refine (amplitude_congr ?_).mpr (hAmp n)
    filter_upwards [toAmp_toEnergy c (x n)] with k hk
    simp only [weightAmp,hk]

theorem BroadEntry.squareFlat (h : BroadEntry c L b x) (_hL : Tendsto L atTop atTop)
    (_hb : Tendsto b atTop (𝓝 0))
    (hsmall : Tendsto (fun n => (b n)^2 * Real.sqrt (1 + (W.stage ((L n)^5) : ℝ))) atTop (𝓝 0)) :
    BroadFlat c W L (fun n => toEnergy c (x n)) := by
  obtain ⟨A,_,hA⟩ := h.input.size 1
  have hBound : Tendsto (fun n => A^2 * ((b n)^2 * Real.sqrt (1 + (W.stage ((L n)^5) : ℝ))))
      atTop (𝓝 0) := by simpa only [mul_zero] using hsmall.const_mul (A^2)
  apply h.frequencyFlat
  refine squeeze_zero' (.of_forall fun n => by positivity) ?_ hBound
  filter_upwards [hA] with n hN
  have hFreq := (broad_frequency_valid (h.input.valid n) (h.input.weighted n 1)).2.trans hN
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.sqrt_nonneg _) hFreq 2)
    (Real.sqrt_nonneg _)).trans_eq (by rw [mul_pow, sq_abs, mul_assoc])

theorem broad_square_of_soft
    (hsmall : Tendsto (fun n => (b n)^2 * (1 + (W.stage ((L n)^5) : ℝ))) atTop (𝓝 0)) :
    Tendsto (fun n => (b n)^2 * Real.sqrt (1 + (W.stage ((L n)^5) : ℝ))) atTop (𝓝 0) := by
  refine squeeze_zero (fun _ => by positivity) (fun n => ?_) hsmall
  rw [Real.sqrt_eq_rpow]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_self_of_one_le (le_add_of_nonneg_right (Nat.cast_nonneg _)) (by norm_num))
    (sq_nonneg _)

theorem BroadEntry.flat (h : BroadEntry c L b x) (hL : Tendsto L atTop atTop) (hb : Tendsto b atTop (𝓝 0))
    (hsmall : Tendsto (fun n => (b n)^2 * (1 + (W.stage ((L n)^5) : ℝ))) atTop (𝓝 0)) :
    BroadFlat c W L (fun n => toEnergy c (x n)) := by
  exact h.squareFlat hL hb (broad_square_of_soft hsmall)

/-- On every near shell the comparison polynomial is independent of
the threshold for counted legs. The at-zero parameter is convenient
for applying the physical energy restoration to an unmasked row. -/
theorem BroadFlat.contacts (h : BroadFlat c W L y) (C : WickVertexCubeFamily N)
    (hw : Scheduled W j₀ w) (hL : Tendsto L atTop atTop)
    (hδ : 0 < δ) (ha : 0 < a) :
    ∀ᶠ n in atTop, ∀ (hl : 1 ≤ L n) (i : ℕ), r (w.d+i) ≤ L n^(102/100:ℝ) →
      SmoothEnergy (y n) → ∀ (hf : Amplitude (toAmp c (y n))) (B : ℝ) (T : EndE),
      BroadTaylorRow C w i δ a B hl hf T ↔ BroadLowRow C w i hl hf T := by
  have hLength : 0 < c.length := Real.sqrt_pos.mpr (mul_pos c.gravity c.quantum)
  obtain ⟨ε,hε,hRow⟩ := broad_taylor_of_bound C w hδ ha (sq_pos_of_pos hLength)
  filter_upwards [h.weighted,h.square.eventually_le_const hε,hL.eventually_ge_atTop 1]
    with n hAmp hW hl'
  intro hl i hi hy hf B T
  have hs : w.J i ≤ (W.stage ((L n)^5) : ℝ) := by
    rw [hw.index]
    refine Nat.cast_le.mpr (W.increasing (hi.trans ?_))
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hl' (by norm_num)
  have hSq : responseCoherentSquareCenter (toAmp c (y n)) =
      normAmp (weightAmp (fun k => ‖k‖) (toAmp c (y n)))^2 := by
    rw [responseCoherentSquareCenter, ← amp_density_integral hAmp]
    simp_rw [sq_weightAmp]
  rw [hSq] at hW
  have hT {U : EndE} := hRow hl i B hf (T := U)
    (fun t => broad_profile_frequency_square c (L n) B t hAmp)
    ((mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (add_le_add le_rfl hs)) (sq_nonneg _)).trans hW)
  refine ⟨hT,?_⟩
  intro h
  obtain ⟨U,hU⟩ := broad_taylor_row C w i δ a B hl hy hf
  obtain ⟨P,Q,hC,hEq⟩ := h
  obtain ⟨P',Q',hC',hEq'⟩ := hT hU
  obtain ⟨rfl,rfl⟩ := hC.unique hC'
  rwa [hEq,← hEq']

/-- With threshold parameter zero only zero-frequency legs are counted. -/
theorem broad_smooth_zero (c : Constants) (hδ : 0 < δ) (ha : 0 < a) (s u : ℝ) (hu : 1 < u) :
    newtonGlobalSmooth c δ a 0 s u = 1 := by
  ext v
  apply completedSectors.ext
  intro n
  filter_upwards [newton_global_smooth_wave c δ a 0 s u n v] with k hk
  have hz (t : ℝ) : (newtonColourCharge c 0 t).value n k = 0 := by
    simp only [newtonColourCharge]
    apply Finset.sum_eq_zero
    intro i _
    simp only [Real.sqrt_zero, inv_zero]
    split
    · rename_i h
      have he := le_antisymm h (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg (k i)))
      simp [he,sq_nonneg t]
    · rfl
  have hOne := newtonColourCut_one δ a u 0 0 hδ ha hu le_rfl
    (by rw [mul_zero]; positivity) (by rw [mul_zero]; positivity)
  change _ = completedSectors.wave n v k
  simpa only [hz,hOne,Complex.ofReal_one,one_smul] using hk

end QG.Scalar.Dynamics.Radiation
