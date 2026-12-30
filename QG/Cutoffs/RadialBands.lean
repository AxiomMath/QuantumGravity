import QG.Cutoffs.BandEntries
import QG.Spectral.Bands

/-! Simultaneous band envelope for all late walled truncations.
No bound on the bandwidth of the full polynomial is required. -/

noncomputable section
open Filter
namespace QG.Cutoffs
open ScalarModel Oscillator Spectral

private def entryCost (C : ℝ) : ℕ → ℝ
  | 0 => C
  | i+1 => dyadic (i+1+4)

private theorem supportBudget (K n t : ℕ) (ht : K ≤ t) :
    (2*(2*(K+t))+1)^n ≤ (4*t+1)^(2*n) := by
  rw [pow_mul]
  exact Nat.pow_le_pow_left (by nlinarith [Nat.le_self_pow (by decide : 2 ≠ 0) t]) n

private theorem stepBudget {L : ℝ} (hL : 0 ≤ L) (K t : ℕ) (ht : K ≤ t) :
    logCost L (2*(K+t)) ≤ 6 * L * Real.sqrt t := by
  have hu : Real.sqrt (↑(2*(K+t)) : ℝ) ≤ 2 * Real.sqrt t := by
    apply Real.sqrt_le_iff.mpr
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    exact ⟨by positivity,by push_cast; linarith [show (K : ℝ) ≤ t by exact_mod_cast ht]⟩
  unfold logCost
  nlinarith only [mul_le_mul_of_nonneg_left hu hL]

def radialBands (K n : ℕ) {C L : ℝ} (hC : 0 ≤ C) (hL : 0 ≤ L) : BandBounds :=
  BandBounds.ofGeometric
    (fun t => (2*(2*(K+t))+1)^n)
    (entryCost C)
    (fun t => logCost L (2*(K+t)))
    (fun t => logModulus L (2*(K+t)))
    (fun t => by cases t with
      | zero => exact hC
      | succ t => unfold entryCost dyadic; positivity)
    (fun _ => by unfold logCost; positivity)
    (fun _ => logModulusNonneg hL _) (fun _ => logModulusLimit L _) (2*n) (6*L)
    (by positivity) (by
      filter_upwards [eventually_ge_atTop K,eventually_gt_atTop 0] with t ht hpos
      refine ⟨supportBudget K n t ht, ?_,stepBudget hL K t ht⟩
      cases t with
      | zero => omega
      | succ t => simp [entryCost,dyadic,one_div])

variable {n : ℕ} {hbar : ℝ} {H : Hilbert} {hh : 0 < hbar}
    {U : H.E ≃ₗᵢ[ℂ] Osc n} {P : Expansion n}

namespace RadialTests

variable (R : RadialTests hh U P)

theorem envelopeOf {C L : ℝ} (hC : 0 ≤ C) (hL : 0 ≤ L)
    (hfirst : ∀ (b : Series) (k : ℕ), 0 < k → ∀ (w : Wall) i j,
      ‖coreEntry hh U R.first i j‖ ≤ C * R.axis b k w j)
    (b : Series) (k : ℕ) (hk : 0 < k) (w : Wall) (e : ℝ) (hl : LogProfile (R.scaled b k w) L) :
    (radialBands R.K n hC hL).Represents (coreEntry hh U (R.extended b k w e)) (R.axis b k w) := by
  refine ⟨R.bands k,R.bandSum b k w e,fun t => sparse_of_shift (R.bandSupport k t), ?_,?_⟩
  · intro t i j
    change ‖R.bands k t i j‖ ≤ entryCost C t * _
    cases t with
    | zero => exact hfirst b k hk w i j
    | succ t =>
      rw [bands]
      split
      · exact R.remainderEstimate b ‹_› w i j
      · rw [Pi.zero_apply, Pi.zero_apply, norm_zero]
        exact mul_nonneg (by unfold entryCost dyadic; positivity)
          (zero_le_one.trans (hl.one _))
  · intro t i j he
    have hs := R.bandSupport k t i j he
    exact hl.band hs.level_le hs.symm.level_le

theorem envelope (hn : 0 < n) {L : ℝ} (hL : 0 ≤ L) :
    ∃ B : BandBounds, ∀ (b : Series) (k : ℕ), 0 < k → ∀ (w : Wall) (e : ℝ),
      LogProfile (R.scaled b k w) L →
      B.Represents (coreEntry hh U (R.extended b k w e)) (R.axis b k w) := by
  obtain ⟨C,hC,hfirst⟩ := R.firstEstimate hn
  exact ⟨radialBands R.K n hC hL,R.envelopeOf hC hL hfirst⟩

end RadialTests
end QG.Cutoffs
