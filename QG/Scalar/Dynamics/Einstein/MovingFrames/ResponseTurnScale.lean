import QG.Scalar.Dynamics.Radiation.Shares.LargeBroadHighIncrement

/-! The signed pair comparison only sees the actual entry and its
physical frequency square. A price of order |b| is quadratic at
√|b|, so this comparison applies also at non-annular linear labels.
Only the auxiliary entry test uses the enlarged scale. -/

noncomputable section
open Filter
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Radiation
open Canonical.RadialDelay (Windows)
open private annular_zero from QG.Scalar.Fields.Reconstruction.ReadingBasis
open private toEnergy_zero from QG.Scalar.Dynamics.Radiation.SoftModes.ClosingListReturn

set_option autoImplicit false

variable {c : Constants} {L b : ℕ → ℝ}

def responseTurnScale (b : ℕ → ℝ) (n : ℕ) : ℝ := Real.sqrt |b n|

theorem response_turn_signal (h : SmallSignal L b) : SmallSignal L (responseTurnScale b) := by
  refine ⟨h.1,tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩⟩
  · change Tendsto (fun n => Real.sqrt |b n|) atTop (𝓝 0)
    simpa only [abs_zero,Real.sqrt_zero] using
      (h.2.mono_right nhdsWithin_le_nhds).abs.sqrt
  · have hn : ∀ᶠ n in atTop, b n ≠ 0 := h.2.eventually self_mem_nhdsWithin
    exact hn.mono fun n hb => ne_of_gt (Real.sqrt_pos.mpr (abs_pos.mpr hb))

theorem response_turn_expansion (W : Windows) (δ a : ℝ) (hs : SmallSignal L b)
    {x : ℕ → Amp} (h : BroadEntry c L b x) :
    ∃ v, BroadShareExpansion c W δ a L (responseTurnScale b) x 0 v := by
  let β := responseTurnScale b
  have he (n : ℕ) : (β n)^2 = |b n| := Real.sq_sqrt (abs_nonneg _)
  have hβ := response_turn_signal hs
  have hEntry : BroadEntry c L β x := by
    refine ⟨broad_input_mono h.input ?_,h.intervals⟩
    filter_upwards [(hβ.2.mono_right nhdsWithin_le_nhds).eventually_le_const zero_lt_one]
      with n hn
    rw [← he,abs_of_nonneg (show 0 ≤ β n from Real.sqrt_nonneg _),pow_two]
    exact mul_le_of_le_one_right (Real.sqrt_nonneg _) hn
  have hCost : MiddleInput (fun n => broadShareCost W δ a L β n * (β n)^2) x :=
    broad_input_mono h.input (.of_forall fun n => by
      rw [he]
      exact le_mul_of_one_le_left (abs_nonneg _) (broad_share_cost W δ a L β n))
  obtain ⟨v,hv,hr,_⟩ := broad_high_increment (c := c) (b := β) hβ hCost
    (g := fun n => ((β n)^2)⁻¹ • x n) (by
      simp only [sub_self,toEnergy_zero]
      exact BroadCoefficientError.zero c)
  exact ⟨v,hEntry,annular_zero,hv,by simpa only [smul_zero,zero_add] using hr⟩

end QG.Scalar.Dynamics.Einstein
