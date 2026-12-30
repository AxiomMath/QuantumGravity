import QG.Scalar.Dynamics.Radiation.Shares.ClosingListBroadFrequencyGrowth
import QG.Scalar.Dynamics.Radiation.Trials.BroadEntry
import QG.Scalar.Dynamics.Radiation.Shares.SharpBroadSquare
import QG.Scalar.Dynamics.Einstein.Opening.OpeningRadius

/-! Strict squared-frequency support for small broad entry labels. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Fields Scattering Einstein
open Canonical.RadialDelay (Windows)
open Scattering.RadialRegistration (base)

set_option autoImplicit false
set_option synthInstance.maxSize 4096

/-- The squared-frequency cap is uniform in the broad input column and the
rate of its approximation. -/
theorem BroadEntry.frequency_band {c : Constants} {L b : ℕ → ℝ} {x : ℕ → Amp}
    (hx : BroadEntry c L b x) (W : Windows) (hL : Tendsto L atTop atTop)
    (hb : Tendsto b atTop (𝓝 0)) {α : ℝ} (hα : 0 < α) (hα' : α ≤ 1)
    {H : ℝ} (hH : 0 < H) (hSmall : ∀ᶠ n in atTop,
      normAmp (weightAmp (fun k => ‖k‖) (x n))^2 ≤ H * (W.stage (L n^5) : ℝ)^(-α)) :
    ∃ K > (0 : ℝ), ∀ {R D : ℕ → ℝ} {v : ℕ → completedHilbert.E},
      BroadInputs (base c) L R D v → ∀ p > (0 : ℝ), ∀ᶠ n in atTop,
        let u : completedHilbert.E :=
          pulseLabFrame (base c) completedSectors (L n) (broadFrameLabel c L x n) (v n)
        ∃ z : completedHilbert.E, ‖u-z‖ ≤ L n^(-p)*D n ∧
          ∀ m, ∀ᵐ k ∂volume, completedSectors.wave m z k ≠ 0 →
            (∑ i, frequency c (k i)^2) < K * (W.stage (L n^5) : ℝ)^(-α) := by
  let y (n : ℕ) := toEnergy c (x n)
  have hy := (hx.labels hL hb W).1
  let B : ℝ := 1 + 2 * H
  have hB : 1 ≤ B := le_add_of_nonneg_right (by positivity)
  have hLength : 0 < c.length := Real.sqrt_pos_of_pos (mul_pos c.gravity c.quantum)
  refine ⟨c.length^2 * B, mul_pos (sq_pos_of_pos hLength) (zero_lt_one.trans_le hB), ?_⟩
  intro R D v hv p hp
  have hPow : Tendsto (fun n => L n^5) atTop atTop :=
    (tendsto_pow_atTop (by decide : (5 : ℕ) ≠ 0)).comp hL
  filter_upwards [hL.eventually_ge_atTop (1 : ℝ), (W.unbounded.comp hPow).eventually_gt_atTop 0,
    opening_radius_slow W zero_lt_one hL (3/40) (by norm_num),
    hSmall, BroadInputs.square hL hy hv hp]
    with n hL₁ hStage hSlow hSmall hCut
  have hL₀ := zero_lt_one.trans_le hL₁
  let t : ℝ := W.stage (L n^5)
  let J := B * t^(-α)
  have ht : 0 < t := by
    change 0 < W.stage (L n^5) at hStage
    change 0 < (W.stage (L n^5) : ℝ)
    exact_mod_cast hStage
  have hStageBound : t ≤ L n^(3/20 : ℝ) := by
    have hRadius := opening_radius_pos W zero_lt_one (L n)
    rw [abs_of_pos (inv_pos.mpr hRadius), zero_add] at hSlow
    calc
      t ≤ 1 + t := le_add_of_nonneg_left zero_le_one
      _ = ((openingRadius W 1 (L n))⁻¹)^2 := by
        change 1 + t = ((1 / Real.sqrt (1 + t))⁻¹)^2
        rw [one_div, inv_inv, Real.sq_sqrt (by positivity)]
      _ ≤ (L n^(3/40 : ℝ))^2 := pow_le_pow_left₀ (inv_nonneg.mpr hRadius.le) hSlow 2
      _ = _ := by rw [← Real.rpow_mul_natCast hL₀.le]; norm_num
  have hPower : 0 ≤ t^(-α) := Real.rpow_nonneg ht.le _
  have hFloor : L n^(-3/20 : ℝ) ≤ J := calc
    _ = (L n^(3/20 : ℝ))^(-(1 : ℝ)) := by
      rw [← Real.rpow_mul hL₀.le]
      norm_num
    _ ≤ (L n^(3/20 : ℝ))^(-α) := Real.rpow_le_rpow_of_exponent_le
      (Real.one_le_rpow hL₁ (by norm_num)) (neg_le_neg hα')
    _ ≤ t^(-α) := Real.rpow_le_rpow_of_nonpos ht hStageBound (neg_nonpos.mpr hα.le)
    _ ≤ _ := le_mul_of_one_le_left hPower hB
  have hCentre : responseCoherentSquareCenter (toAmp c (y n)) ≤ J/2 := by
    rw [show y n = toEnergy c (x n) from rfl,
      broad_frequency_center (broad_frequency_valid (hx.input.valid n) (hx.input.weighted n 1)).1]
    refine hSmall.trans ?_
    change H * t^(-α) ≤ (1 + 2 * H) * t^(-α) / 2
    linarith only [hPower]
  obtain ⟨z, hz, hSupport⟩ := hCut hFloor hCentre
  refine ⟨z, hz, ?_⟩
  intro m
  filter_upwards [hSupport m] with k hSupport hNonzero
  calc
    (∑ i, frequency c (k i)^2) = c.length^2 * responseSquareObservable.value m k := by
      simp only [frequency, mul_pow, responseSquareObservable, Finset.mul_sum]
    _ < c.length^2 * J := mul_lt_mul_of_pos_left (hSupport hNonzero) (sq_pos_of_pos hLength)
    _ = _ := (mul_assoc _ _ _).symm

/-- A uniform input-strength bound also controls the physical square. -/
theorem BroadEntry.frequency_size {c : Constants} {L b : ℕ → ℝ} {x : ℕ → Amp}
    (hx : BroadEntry c L b x) :
    ∃ K > (0:ℝ), ∀ᶠ n in atTop,
      normAmp (weightAmp (fun k => ‖k‖) (x n))^2 ≤ K * (b n)^2 := by
  obtain ⟨K,_,hK⟩ := hx.input.size 1
  refine ⟨1+K^2,by positivity,?_⟩
  filter_upwards [hK] with n hn
  have h := (broad_frequency_valid (hx.input.valid n) (hx.input.weighted n 1)).2.trans hn
  refine (pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2).trans ?_
  rw [mul_pow,sq_abs]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (sq_nonneg _)

theorem BroadEntry.square_band {c : Constants} {L b : ℕ → ℝ} {x : ℕ → Amp}
    (hx : BroadEntry c L b x) (W : Windows) (hL : Tendsto L atTop atTop)
    (hb : Tendsto b atTop (𝓝 0)) {α : ℝ} (hα : 0 < α) (hα' : α ≤ 1)
    (hSmall : ∀ᶠ n in atTop, (b n)^2 ≤ 2 * (W.stage (L n^5) : ℝ)^(-α)) :
    ∃ K > (0 : ℝ), ∀ {R D : ℕ → ℝ} {v : ℕ → completedHilbert.E},
      BroadInputs (base c) L R D v → ∀ p > (0 : ℝ), ∀ᶠ n in atTop,
        let u : completedHilbert.E :=
          pulseLabFrame (base c) completedSectors (L n) (broadFrameLabel c L x n) (v n)
        ∃ z : completedHilbert.E, ‖u-z‖ ≤ L n^(-p)*D n ∧
          ∀ m, ∀ᵐ k ∂volume, completedSectors.wave m z k ≠ 0 →
            (∑ i, frequency c (k i)^2) < K * (W.stage (L n^5) : ℝ)^(-α) := by
  obtain ⟨K,hK,hFreq⟩ := hx.frequency_size
  apply hx.frequency_band W hL hb hα hα' (H := K*2) (by positivity)
  filter_upwards [hSmall,hFreq] with n hn hF
  rw [mul_assoc]
  exact hF.trans (mul_le_mul_of_nonneg_left hn hK.le)

end QG.Scalar.Dynamics.Radiation
