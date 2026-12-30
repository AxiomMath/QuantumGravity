import QG.ScalarModel.Motion
import QG.ScalarModel.Processes

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel

set_option autoImplicit false

/-- The radius supplies the replacement strength on either branch.
Outside the ball the reciprocal price is bounded by the radius price. -/
theorem response_split_strength {L b r : ℕ → ℝ}
    (hb : SmallSignal L b) (hr : ∀ᶠ n in atTop, 0 < r n)
    (hSmall : Tendsto r atTop (𝓝 0))
    (hSlow : subpower atTop L (fun n => (r n)⁻¹) 0) :
    ∃ u v : ℕ → ℝ, SmallSignal L u ∧ SmallSignal L v ∧
      (∀ᶠ n in atTop, |u n| ≤ r n) ∧ subpower atTop L (fun n => (v n)⁻¹) 0 ∧
      (∀ n, b n = u n ∨ b n = v n) := by
  let u (n : ℕ) := if |b n| ≤ r n then b n else r n
  let v (n : ℕ) := if |b n| ≤ r n then r n else b n
  have hrSignal : Tendsto r atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hSmall, hr.mono fun _ hn => hn.ne'⟩
  have hSignal (z : ℕ → ℝ) (hz : ∀ n, z n = b n ∨ z n = r n) : SmallSignal L z := by
    refine ⟨hb.1, tendsto_def.mpr ?_⟩
    intro U hU
    filter_upwards [hb.2.eventually hU, hrSignal.eventually hU] with n hbn hrn
    change U (z n)
    rcases hz n with hn | hn
    · simpa only [hn] using hbn
    · simpa only [hn] using hrn
  refine ⟨u, v, hSignal u ?_, hSignal v ?_, ?_, ?_, ?_⟩
  · intro n
    by_cases hn : |b n| ≤ r n <;> simp [u, hn]
  · intro n
    by_cases hn : |b n| ≤ r n <;> simp [v, hn]
  · filter_upwards [hr] with n hPos
    by_cases hn : |b n| ≤ r n
    · simpa only [u, ite_eq_left hn] using hn
    · simp only [u, ite_eq_right hn, abs_of_pos hPos, le_rfl]
  · intro ε hε
    filter_upwards [hr, hSlow ε hε] with n hPos hBound
    by_cases hn : |b n| ≤ r n
    · simpa only [v, ite_eq_left hn] using hBound
    · simp only [v, ite_eq_right hn, abs_inv]
      exact (inv_anti₀ hPos (le_of_not_ge hn)).trans
        (by simpa only [abs_of_pos (inv_pos.mpr hPos)] using hBound)
  · intro n
    by_cases hn : |b n| ≤ r n <;> simp [u, v, hn]

end QG.Scalar.Fields
