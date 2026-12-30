import QG.Scalar.Dynamics.Einstein.Response.ResponseLabelTaylor
import QG.Scalar.Dynamics.Einstein.MovingFrames.ScaleLabel

/-! The weighted derivative prices give the moving label jet. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields

set_option autoImplicit false

theorem ResponseCurve.jet {G L b : ℕ → ℝ} {x : ℕ → ℝ → Amp}
    (h : ResponseCurve G x) (hG : ∀ n, 1 ≤ G n) (hL : Tendsto L atTop atTop)
    (hSlow : subpower atTop L G 0) (hb : ∀ᶠ n in atTop, |b n| < responseWidth (G n)) :
    ScaleLabelJet L (fun n t => x n (b n + t)) := by
  have hLocal := (h.regular.and hb).mono fun n hn =>
    response_label_taylor (x := x n) (u := b n)
      ((response_near hn.2).mono fun t ht => ⟨(hn.1 t ht).1, fun m => ((hn.1 t ht).2 m).1⟩)
      (fun m => ((hn.1 (b n) hn.2).2 m).2)
  obtain ⟨d, hd⟩ := hLocal.choice
  obtain ⟨e, he⟩ := hd.choice
  obtain ⟨r, hR⟩ := he.choice
  have hBase : ScaleLabel L (fun n => x n (b n)) := by
    refine ⟨(h.regular.and hb).mono fun n hn => ⟨(hn.1 (b n) hn.2).1,
      fun m => ((hn.1 (b n) hn.2).2 m).1⟩, ?_⟩
    intro m ε hε
    obtain ⟨D, hD, hPrice⟩ := h.size m
    filter_upwards [hb, hPrice, ((tendsto_rpow_atTop hε).comp hL).eventually_ge_atTop D]
      with n hn hPrice hLarge
    exact (hPrice (b n) hn).trans
      ((mul_le_of_le_one_right hD (hn.le.trans (response_width_le (hG n)))).trans hLarge)
  have hFirst : ScaleLabel L d := by
    refine ⟨hR.mono fun _ hn => ⟨hn.1.1, fun m => (hn.1.2 m).1⟩, ?_⟩
    intro m ε hε
    obtain ⟨D, _, hPrice⟩ := h.price m
    filter_upwards [hb, hPrice, hR, ((tendsto_rpow_atTop hε).comp hL).eventually_ge_atTop D]
      with n hn hPrice hJet hLarge
    rw [← ampLp_norm (hJet.1.2 m).1]
    change ‖responseLabel m (d n)‖ ≤ _
    rw [(hJet.1.2 m).2]
    exact (hPrice (b n) hn).first.trans hLarge
  have hSecond : ScaleLabel L e := by
    refine ⟨hR.mono fun _ hn => ⟨hn.2.1.1, fun m => (hn.2.1.2 m).1⟩, ?_⟩
    intro m ε hε
    obtain ⟨D, hD, hPrice⟩ := h.price m
    let δ := ε / 2
    have hδ : 0 < δ := half_pos hε
    filter_upwards [hb, hPrice, hR, hSlow δ hδ, hL.eventually_gt_atTop (0 : ℝ),
      ((tendsto_rpow_atTop hδ).comp hL).eventually_ge_atTop D] with n hn hPrice hJet hSlow hl hLarge
    have hGn : 0 ≤ G n := zero_le_one.trans (hG n)
    have hPower : G n ≤ (L n)^δ := by simpa only [zero_add, abs_of_nonneg hGn] using hSlow
    rw [← ampLp_norm (hJet.2.1.2 m).1]
    change ‖responseLabel m (e n)‖ ≤ _
    rw [(hJet.2.1.2 m).2, norm_smul, Real.norm_of_nonneg (by norm_num : 0 ≤ (1/2 : ℝ))]
    calc
      _ ≤ D * G n := (mul_le_of_le_one_left (norm_nonneg _) (by norm_num)).trans (hPrice (b n) hn).second
      _ ≤ (L n)^δ * (L n)^δ := mul_le_mul hLarge hPower hGn (Real.rpow_nonneg hl.le _)
      _ = _ := by rw [← Real.rpow_add hl, show δ + δ = ε from add_halves ε]
  unfold ScaleLabelJet
  simpa only [add_zero] using And.intro hBase ⟨d, e, r, hFirst, hSecond, hR.mono fun _ hn => hn.2.2⟩

end QG.Scalar.Dynamics.Einstein
