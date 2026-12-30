import QG.Scalar.Dynamics.Einstein.Response.ResponseCurve
import QG.Scalar.Dynamics.Einstein.Rotations.MiddleFlow
import QG.Scalar.Dynamics.Einstein.Rotations.MiddleWeightedMotion

/-! The small-strength classical rotation for the whole open control
interval. For each strength use the same signed arc at all weights. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Scattering
open Canonical.RadialDelay (Windows)
open QG.Scalar.Integration.RegisteredSplitting (Scheduled)

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096

variable {c : Constants} {N j₀ : ℕ} {W : Windows} {w : SplittingWindows N c}

structure ResponseArc (C : WickVertexCubeFamily N) (w : SplittingWindows N c)
    (W : Windows) (I : ℕ → Finset ℕ) (L : ℕ → ℝ) (x : ℕ → ℝ → Amp)
    (f : ℕ → ℝ → ℝ → Amp) : Prop where
  entry : ResponseCurve (responseRoot W ∘ L) x
  motion : ∀ᶠ n in atTop, ∃ hL : 1 ≤ L n, ∀ u, |u| < responseWidth (responseRoot W (L n)) →
    ∃ hf : ∀ s, Amplitude (f n u s), f n u 0 = x n u ∧
      (∀ s m, Amplitude (weightAmp (labelWeight m) (f n u s))) ∧
      ∀ s ∈ Icc (-1:ℝ) 1, ∀ m, HasDerivAt
        (fun t => responseLabel m (L n • f n u t))
        (responseLabel m (middleSpeed C w (I n) hL (hf s))) s
  growth : ∀ m, ∀ᶠ n in atTop, ∀ u, |u| < responseWidth (responseRoot W (L n)) →
    ∀ s ∈ Icc (-1:ℝ) 1, normAmp (weightAmp (labelWeight m) (f n u s)) ≤
      2 * normAmp (weightAmp (labelWeight m) (x n u))

theorem response_arc (C : WickVertexCubeFamily N) (hw : Scheduled W j₀ w)
    (I : ℕ → Finset ℕ) {L : ℕ → ℝ} {x : ℕ → ℝ → Amp} (hL : Tendsto L atTop atTop)
    (hx : ResponseCurve (responseRoot W ∘ L) x) :
    ∃ f, ResponseArc C w W I L x f := by
  classical
  obtain ⟨B,hB,hx₂⟩ := hx.size 2
  let D := 1+B
  have hD : 0 < D := by unfold D; positivity
  let r (n : ℕ) := responseWidth (responseRoot W (L n))
  have hr (n) : 0 < r n := response_width_pos (response_root_one W _)
  have hsmall (n) : r n ≤ openingRadius W 1 (L n) := by
    have h := response_root_one W (L n)
    rw [openingRadius,one_div]
    exact (inv_le_inv₀ (by positivity : 0 < responseRoot W (L n)^3)
      (zero_lt_one.trans_le h)).mpr (le_self_pow₀ h (by decide))
  have hExist : ∀ᶠ n in atTop, ∃ hl : 1 ≤ L n,
      ∀ u, |u| < r n → ∃ (p : ℝ → Amp) (hp : ∀ t, Amplitude (p t)), p 0 = x n u ∧
        (∀ t m, Amplitude (weightAmp (labelWeight m) (p t))) ∧
        ∀ t ∈ Icc (-1:ℝ) 1, normAmp (weightAmp (labelWeight 2) (p t)) ≤ 2*D*r n ∧
          ∀ m, HasDerivAt (fun s => responseLabel m (L n • p s))
            (responseLabel m (middleSpeed C w (I n) hl (hp t))) t := by
    filter_upwards [hx.regular,hx₂,hL.eventually_ge_atTop 1,hL.eventually (middle_flow C hw hD)]
      with n hreg hX hl flow
    refine ⟨hl,fun u hu => ?_⟩
    obtain ⟨ha,hW⟩ := hreg u hu
    exact flow (I n) hl (hr n) (hsmall n) ha (fun m => (hW m).1)
      ((hX u hu).trans (mul_le_mul (le_add_of_nonneg_left zero_le_one) hu.le
        (abs_nonneg _) hD.le))
  obtain ⟨n₀,htail⟩ := eventually_atTop.1 hExist
  let f (n : ℕ) (u : ℝ) : ℝ → Amp :=
    if h : n₀ ≤ n ∧ |u| < r n then ((htail n h.1).choose_spec u h.2).choose else 0
  have chosen {n : ℕ} (hn : n₀ ≤ n) {u : ℝ} (hu : |u| < r n) :
      ∃ hf : ∀ t, Amplitude (f n u t), f n u 0 = x n u ∧
        (∀ t m, Amplitude (weightAmp (labelWeight m) (f n u t))) ∧
        ∀ t ∈ Icc (-1:ℝ) 1, normAmp (weightAmp (labelWeight 2) (f n u t)) ≤ 2*D*r n ∧
          ∀ m, HasDerivAt (fun s => responseLabel m (L n • f n u s))
            (responseLabel m (middleSpeed C w (I n) (htail n hn).choose (hf t))) t := by
    have he : f n u = ((htail n hn).choose_spec u hu).choose :=
      dite_eq_left (show n₀ ≤ n ∧ |u| < r n from ⟨hn,hu⟩)
    rw [he]
    exact ((htail n hn).choose_spec u hu).choose_spec
  refine ⟨f,hx,?_,fun m => ?_⟩
  · filter_upwards [eventually_ge_atTop n₀] with n hn
    refine ⟨(htail n hn).choose,fun u hu => ?_⟩
    obtain ⟨hf,h₀,hW,hd⟩ := chosen hn hu
    exact ⟨hf,h₀,hW,fun t ht => (hd t ht).2⟩
  filter_upwards [eventually_ge_atTop n₀,hL.eventually
    (middle_speed_small C hw m (mul_pos two_pos hD) (by norm_num : (0:ℝ) < 1/2))]
    with n hn hSpeed u hu s hs
  obtain ⟨hf,h₀,hW,hd⟩ := chosen hn hu
  have hl := (htail n hn).choose
  have h := middle_weighted_motion m (zero_lt_one.trans_le hl) (by norm_num : (0:ℝ) ≤ 1/2)
    le_rfl (f n u) (fun t => hW t m) (fun t ht =>
      ⟨_,(middle_support C w (I n) hl (hf t)).2.1 m,(hd t ht).2 m,
        hSpeed (I n) hl (hsmall n) (hf t) (hW t m) (hW t 2) (hd t ht).1⟩)
  rw [← h₀]
  exact (h s hs).2

end QG.Scalar.Dynamics.Einstein
