import QG.Scalar.Dynamics.Radiation.Trials.BroadTrialLocal
import QG.Scalar.Dynamics.Radiation.Trials.BroadEntry
import QG.Scalar.Laboratory.Newton.Flow.NewtonEnergyLabel
import QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingInfraredCut

/-! Local finite-label bounds from eventual bounds on every broad entry. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson
open Canonical.RadialDelay (legEnergy)
open QG.Scalar.Laboratory (newton_energy_label)
open QG.Scalar.Geometry.Dirichlet (amplitude_norm_of_order)
open private amp_indicator_norm_le from QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingInfraredCut

set_option autoImplicit false

/-- Every eventual property of broad entries holds throughout some finite-label
ball at each sufficiently late point of a broad entry. -/
theorem broad_label_ball_local {c : Constants} {L b : ℕ → ℝ} {x : ℕ → Amp} (hs : SmallSignal L b)
    (hx : BroadEntry c L b x) (P : ℕ → Amp → Prop)
    (h : ∀ z, BroadEntry c L b z → ∀ᶠ n in atTop, P n (z n)) :
    ∀ᶠ n in atTop, ∃ p : ℕ, ∃ ρ > (0:ℝ), ∀ z, BroadLabelBall p ρ (x n) z → P n z := by
  classical
  let ρ (n : ℕ) := min |b n| (L n ^ (-1/200 : ℝ))
  let B (n : ℕ) (v : Amp) := BroadLabelBall (n + 1) (ρ n) (x n) v
  have hb : ∀ᶠ n in atTop, b n ≠ 0 := hs.2.eventually self_mem_nhdsWithin
  have hRadius : ∀ᶠ n in atTop, 0 < ρ n := by
    filter_upwards [hb, hs.1.eventually_gt_atTop (0 : ℝ)] with n hn hL
    exact lt_min (abs_pos.mpr hn) (Real.rpow_pos_of_pos hL _)
  have hSelect (n : ℕ) : ∃ v : Amp,
      (B n v ∧ ¬ P n v) ∨ (v = x n ∧ ¬ ∃ w, B n w ∧ ¬ P n w) := by
    by_cases hBad : ∃ w, B n w ∧ ¬ P n w
    · obtain ⟨w, hw⟩ := hBad
      exact ⟨w, Or.inl hw⟩
    · exact ⟨x n, Or.inr ⟨rfl, hBad⟩⟩
  choose z hz using hSelect
  have hValid (n : ℕ) : Amplitude (z n) := by
    rcases hz n with ⟨hw, _⟩ | ⟨he, _⟩
    · exact hw.valid
    · rw [he]
      exact hx.input.valid n
  have hWeighted (n m : ℕ) : Amplitude (weightAmp (labelWeight m) (z n)) := by
    rcases hz n with ⟨hw, _⟩ | ⟨he, _⟩
    · exact hw.weighted m
    · rw [he]
      exact hx.input.weighted n m
  let u (n : ℕ) := z n - x n
  have hu (n : ℕ) : Amplitude (u n) := amplitude_sub (hValid n) (hx.input.valid n)
  have huW (n m : ℕ) : Amplitude (weightAmp (labelWeight m) (u n)) := by
    change Amplitude (weightAmp (labelWeight m) (z n - x n))
    rw [weightAmp_sub]
    exact amplitude_sub (hWeighted n m) (hx.input.weighted n m)
  have hSmall (n m : ℕ) (hm : m ≤ n + 1) (hn : 0 ≤ ρ n) :
      normAmp (weightAmp (labelWeight m) (u n)) ≤ ρ n := by
    rw [← ampLp_norm (huW n m)]
    change ‖ampLp (weightAmp (labelWeight m) (z n - x n))‖ ≤ ρ n
    rw [weightAmp_sub, ampLp_sub (hWeighted n m) (hx.input.weighted n m)]
    rcases hz n with ⟨hw, _⟩ | ⟨he, _⟩
    · exact hw.small m hm
    · simpa only [he, sub_self, norm_zero] using hn
  have huEntry : BroadEntry c L b u := by
    refine ⟨⟨hu, huW, ?_⟩, ⟨Real.sqrt c.hbar, Real.sqrt_nonneg _, ?_⟩⟩
    · intro m
      refine ⟨1, zero_le_one, ?_⟩
      filter_upwards [hRadius, eventually_ge_atTop m] with n hn hmn
      rw [one_mul]
      exact (hSmall n m (hmn.trans (Nat.le_succ n)) hn.le).trans (min_le_left _ _)
    · filter_upwards [hRadius] with n hn lo hi _ _ _ _
      have hSet : MeasurableSet (legEnergy c ⁻¹' Icc lo hi) :=
        measurableSet_Icc.preimage (by unfold legEnergy; fun_prop)
      have hEnergy := newton_energy_label c 0 (hu n) (huW n 1)
      have hNorm := amplitude_norm_of_order hEnergy.1
      calc
        _ ≤ normAmp (toEnergy c (u n)) := amp_indicator_norm_le hNorm.1 hSet
        _ ≤ xNorm 0 (toEnergy c (u n)) := hNorm.2
        _ ≤ Real.sqrt c.hbar * normAmp (weightAmp (labelWeight 1) (u n)) := hEnergy.2
        _ ≤ Real.sqrt c.hbar * L n ^ (-1/200 : ℝ) :=
          mul_le_mul_of_nonneg_left ((hSmall n 1 (Nat.succ_le_succ (Nat.zero_le n)) hn.le).trans
            (min_le_right _ _)) (Real.sqrt_nonneg _)
  have hzEntry : BroadEntry c L b z := by
    have he : (fun n => x n + u n) = z := by
      funext n
      dsimp only [u]
      abel
    rw [← he]
    exact hx.add huEntry
  by_contra hLocal
  obtain ⟨n, hFail, hn, hPassed⟩ :=
    ((not_eventually.mp hLocal).and_eventually (hRadius.and (h z hzEntry))).exists
  apply hFail
  refine ⟨n + 1, ρ n, hn, ?_⟩
  intro v hv
  by_contra hBad
  rcases hz n with ⟨_, hzBad⟩ | ⟨_, hNone⟩
  · exact hzBad hPassed
  · exact hNone ⟨v, hv, hBad⟩

end QG.Scalar.Dynamics.Radiation
