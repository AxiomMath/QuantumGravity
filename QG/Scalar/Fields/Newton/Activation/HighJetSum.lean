import QG.Scalar.Fields.Newton.Activation.HighJetBasic
import QG.Scalar.Fields.Newton.Evolution.HighLivePair

/-! Sum the normalized jets over the same selected live dyads. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Fields

open ScalarModel Boson

set_option autoImplicit false

/-- The two selected indices and the weight apply to both the operator
sum and its scalar symbol. -/
theorem high_jet_sum {c : Constants} {I : Set ℝ} {L : ℕ → ℝ} {y : ℕ → ℝ → Amp}
    {a : ℝ} {d₀ : ℕ → ℝ} {B : ℕ → Finset ℕ}
    {T : ℕ → ℕ → Op completedHilbert} {t : ℕ → ℕ → Amp → ℝ}
    (hL : Tendsto L atTop atTop) (hI : IsCompact I) (ha : 0 < a)
    (hLive : ∀ᶠ n in atTop, 2*a ≤ d₀ n ∧ HighLive a (d₀ n) (B n))
    (hJet : ∀ i : ℕ → ℕ, (∀ᶠ n in atTop, i n ∈ B n) →
      HighJet c I L y (fun n => (L n)⁻¹ • T n (i n)) (fun n => t n (i n))) :
    HighJet c I L y (fun n => (L n)⁻¹ • ∑ i ∈ B n, T n i)
      (fun n f => ∑ i ∈ B n, t n i f) := by
  obtain ⟨i, j, w, hPair⟩ := high_live_pair.{0} ha hLive
  have hWeight : subpower atTop (Real.log ∘ L) w 0 := by
    apply high_subpower_mono (high_subpower_const (Real.tendsto_log_atTop.comp hL) 1)
    exact hPair.mono fun _ hn => (abs_of_nonneg hn.2.2.1.1).trans_le hn.2.2.1.2
  have hi := hJet i (hPair.mono fun _ hn => hn.1)
  have hj := hJet j (hPair.mono fun _ hn => hn.2.1)
  apply (hi.add (hj.smul hL hI hWeight) hL).congr
  filter_upwards [hPair] with n hn
  have hSum := hn.2.2.2
  refine ⟨?_, fun f => (hSum ℝ (fun k => t n k f)).symm⟩
  change (L n)⁻¹ • T n (i n) + w n • ((L n)⁻¹ • T n (j n)) =
    (L n)⁻¹ • ∑ k ∈ B n, T n k
  rw [hSum (Op completedHilbert) (T n), smul_add, smul_comm (w n) (L n)⁻¹ (T n (j n))]

end QG.Scalar.Fields
