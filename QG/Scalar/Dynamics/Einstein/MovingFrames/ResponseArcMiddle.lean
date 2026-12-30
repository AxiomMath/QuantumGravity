import QG.Scalar.Dynamics.Einstein.MovingFrames.ResponseArc
import QG.Scalar.Dynamics.Einstein.Rotations.MiddleArc

/-! Evaluate a response arc at any sequence of interior strengths. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Scattering
open Canonical.RadialDelay (Windows)

set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {c : Constants} {N : ℕ} {W : Windows} {w : SplittingWindows N c}
    {C : WickVertexCubeFamily N} {I : ℕ → Finset ℕ} {L : ℕ → ℝ}
    {x : ℕ → ℝ → Amp} {f : ℕ → ℝ → ℝ → Amp}

/-- Evaluation at interior strengths gives a middle arc at the opening
radius. Zero paths supply the unused initial indices. -/
theorem ResponseArc.middle (h : ResponseArc C w W I L x f) (hL : Tendsto L atTop atTop)
    {b : ℕ → ℝ} (hb : ∀ᶠ n in atTop, |b n| < responseWidth (responseRoot W (L n))) :
    ∃ (a : ℕ → Amp) (g : ℕ → ℝ → Amp),
      MiddleArc C w I L (fun n => openingRadius W 1 (L n)) a g ∧
      (∀ᶠ n in atTop, a n = x n (b n) ∧ g n = f n (b n)) := by
  obtain ⟨n₀, hTail⟩ := eventually_atTop.mp (hb.and h.motion)
  let a (n : ℕ) := if n₀ ≤ n then x n (b n) else 0
  let g (n : ℕ) := if n₀ ≤ n then f n (b n) else 0
  have ha {n : ℕ} (hn : n₀ ≤ n) : a n = x n (b n) := ite_eq_left hn
  have hg {n : ℕ} (hn : n₀ ≤ n) : g n = f n (b n) := ite_eq_left hn
  have hPath (n : ℕ) (hn : n₀ ≤ n) :=
    (hTail n hn).2.choose_spec (b n) (hTail n hn).1
  have hStart (n : ℕ) : g n 0 = a n := by
    by_cases hn : n₀ ≤ n
    · rw [hg hn, ha hn]
      exact (hPath n hn).choose_spec.1
    · simp only [a, g, ite_eq_right hn, Pi.zero_apply]
  have hValid (n : ℕ) (t : ℝ) : Amplitude (g n t) := by
    by_cases hn : n₀ ≤ n
    · rw [hg hn]
      exact (hPath n hn).choose t
    · simpa only [g, ite_eq_right hn, Pi.zero_apply] using zero_amplitude
  have hWeighted (n : ℕ) (t : ℝ) (m : ℕ) :
      Amplitude (weightAmp (labelWeight m) (g n t)) := by
    by_cases hn : n₀ ≤ n
    · rw [hg hn]
      exact (hPath n hn).choose_spec.2.1 t m
    · have hZero : weightAmp (labelWeight m) 0 = 0 := by
        funext k
        exact smul_zero _
      simpa only [g, ite_eq_right hn, Pi.zero_apply, hZero] using zero_amplitude
  let G (n : ℕ) := responseRoot W (L n)
  let r (n : ℕ) := openingRadius W 1 (L n)
  have hr (n : ℕ) : r n = (G n)⁻¹ := by simp only [r, G, openingRadius, responseRoot, one_div]
  have hCost := response_width_root (G := G) (response_root_large W hL)
  have hSmall (K : ℝ) {δ : ℝ} (hδ : 0 < δ) :
      ∀ᶠ n in atTop, K * responseWidth (G n) ≤ δ * r n := by
    have hLimit : Tendsto (fun n => K * (G n * responseWidth (G n))) atTop (𝓝 0) := by
      simpa only [mul_zero] using hCost.const_mul K
    filter_upwards [hLimit.eventually_lt_const hδ] with n hn
    have hPos : 0 < G n := zero_lt_one.trans_le (response_root_one W (L n))
    rw [hr, ← div_eq_mul_inv, le_div_iff₀ hPos]
    calc
      _ = K * (G n * responseWidth (G n)) := by ring
      _ ≤ δ := hn.le
  have hEntry : MiddleInput r a := by
    refine ⟨fun n => hStart n ▸ hValid n 0, fun n m => hStart n ▸ hWeighted n 0 m, ?_⟩
    intro m
    obtain ⟨D, hD, hSize⟩ := h.entry.size m
    refine ⟨D, hD, ?_⟩
    filter_upwards [eventually_ge_atTop n₀, hSize, hSmall 1 one_pos] with n hn hSize hRadius
    rw [ha hn]
    simp only [one_mul] at hRadius
    have hbn := (hTail n hn).1
    exact (hSize _ hbn).trans (mul_le_mul_of_nonneg_left (hbn.le.trans hRadius) hD)
  refine ⟨a, g, ⟨hEntry, hStart, hValid, hWeighted, ?_, ?_⟩,
    (eventually_ge_atTop n₀).mono fun _ hn => ⟨ha hn, hg hn⟩⟩
  · filter_upwards [eventually_ge_atTop n₀] with n hn
    let hl : 1 ≤ L n := (hTail n hn).2.choose
    refine ⟨hl, fun t ht m => ?_⟩
    obtain ⟨hf, _, _, hd⟩ := hPath n hn
    have hTransport (p : ℝ → Amp) (he : f n (b n) = p) (hp : ∀ s, Amplitude (p s)) :
        HasDerivAt (fun u => responseLabel m (L n • p u))
          (responseLabel m (middleSpeed C w (I n) hl (hp t))) t := by
      subst p
      exact hd t ht m
    exact hTransport (g n) (hg hn).symm (hValid n)
  · intro m δ hδ
    obtain ⟨D, hD, hSize⟩ := h.entry.size m
    filter_upwards [eventually_ge_atTop n₀, hSize, h.growth m, hSmall (3 * D) hδ]
      with n hn hSize hGrowth hRadius t ht
    have hbn := (hTail n hn).1
    have hfW := hWeighted n t m
    have hxW := hEntry.weighted n m
    calc
      _ ≤ normAmp (weightAmp (labelWeight m) (g n t)) +
          normAmp (weightAmp (labelWeight m) (a n)) := by
        rw [weightAmp_sub, ← ampLp_norm (amplitude_sub hfW hxW), ampLp_sub hfW hxW,
          ← ampLp_norm hfW, ← ampLp_norm hxW]
        exact norm_sub_le _ _
      _ ≤ 2 * normAmp (weightAmp (labelWeight m) (x n (b n))) +
          normAmp (weightAmp (labelWeight m) (x n (b n))) := by
        rw [hg hn, ha hn]
        exact add_le_add (hGrowth _ hbn t ht) le_rfl
      _ = 3 * normAmp (weightAmp (labelWeight m) (x n (b n))) := by ring
      _ ≤ 3 * (D * responseWidth (G n)) := mul_le_mul_of_nonneg_left
        ((hSize _ hbn).trans (mul_le_mul_of_nonneg_left hbn.le hD)) (by norm_num)
      _ = (3 * D) * responseWidth (G n) := (mul_assoc _ _ _).symm
      _ ≤ _ := hRadius

end QG.Scalar.Dynamics.Einstein
