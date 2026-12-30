import QG.Scalar.Dynamics.Radiation.Shares.BroadShareApprox
import QG.Scalar.Dynamics.Radiation.Shares.BroadShareCost
import QG.Scalar.Dynamics.Radiation.Trials.BroadEntry

/-! The common-profile comparison on every signed arc, uniformly in its date. -/

noncomputable section

open Filter Set MeasureTheory
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Fields Scattering Einstein
open QG.Scalar.Integration.RegisteredSplitting (Scheduled)
open Canonical.RadialDelay (Windows)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000

variable {c : Constants} {N j₀ : ℕ} {W : Windows} {C : WickVertexCubeFamily N}
    {w : SplittingWindows N c} {δ a A : ℝ} {j : ℕ → ℕ} {z : Bool} {L b : ℕ → ℝ}
    {x y : ℕ → Amp} {f : ℕ → ℝ → Amp} {u : Amp} {v : ℕ → Amp}

theorem broad_share_arc (h : OpeningArc C w δ a j z L x f)
    (hw : Scheduled W j₀ w) (hW : TrialOnsets W) (hδ : 0 < δ) (ha : 0 < a)
    (hs : SmallSignal L b) (hA : 0 < A) (hTop : ∀ᶠ n in atTop, r (j n) ≤ A*L n)
    (hm : ∀ᶠ n in atTop, r (j n)^(2/3:ℝ) ≤ (L n)^(98/100:ℝ))
    (hx : BroadEntry c L b x) (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∃ hl : 1 ≤ L n, ∀ t ∈ Icc (-1 : ℝ) 1,
      ∃ v : Amp, Amplitude (weightAmp (labelWeight m) v) ∧
        HasDerivAt (fun s => ampLp (weightAmp (labelWeight m) (L n • f n s)))
          (ampLp (weightAmp (labelWeight m) v)) t ∧
        normAmp (weightAmp (labelWeight m) (v - broadShare W δ a (L n) (b n) •
          middleSpeed C w (broadJetIndices w.d z (L n)) hl (h.valid n t))) ≤
            L n * (ε*(b n)^2) := by
  obtain ⟨D,hD,hSize⟩ := hx.input.size (m+2)
  let K := 1 + 2*D
  have hK : 1 ≤ K := le_add_of_nonneg_right (by positivity)
  have hb : Tendsto (fun n => K*|b n|) atTop (𝓝 0) := by
    simpa only [abs_zero,mul_zero] using
      (hs.2.mono_right nhdsWithin_le_nhds).abs.const_mul K
  have hne : ∀ᶠ n in atTop, b n ≠ 0 := hs.2.eventually self_mem_nhdsWithin
  filter_upwards [hs.1.eventually (broad_share_approx C hw hW hδ ha hA m hK hε),
    hTop,hm,h.motion,h.growth (m+2),hSize,hb.eventually_le_const zero_lt_one,hne]
    with n hApprox hTop hm ⟨hl,M,T,ret,hMotion⟩ hGrowth hSize hSmall hne
  refine ⟨hl,?_⟩
  intro t ht
  have hf := h.valid n t
  have hfw := h.weighted n t
  have hBound : normAmp (weightAmp (labelWeight (m+2)) (f n t)) ≤ K*|b n| := by
    apply (hGrowth t ht).trans
    calc
      _ ≤ 2*(D*|b n|) := mul_le_mul_of_nonneg_left hSize (by norm_num)
      _ ≤ K*|b n| := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (abs_nonneg _)
  refine ⟨openingSpeed C w δ a (j n) M T hl hf,
    (opening_speed_support C w δ a (j n) M T hl hf hfw).2.1 m, (hMotion t ht).2 m,?_⟩
  rw [← mul_assoc]
  exact hApprox hl ret hTop hm hf hfw (abs_pos.mpr hne) hBound hSmall

end QG.Scalar.Dynamics.Radiation
