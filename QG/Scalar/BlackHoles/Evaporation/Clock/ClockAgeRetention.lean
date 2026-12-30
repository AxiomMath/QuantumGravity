import QG.Scalar.BlackHoles.Evaporation.Clock.ClockTaperedRetention
import QG.Scalar.BlackHoles.Evaporation.Clock.ClockRecoilAge

/-! Control the packed clock inverse by an age-localized comparison in
the same Hilbert-valued recoil fibre. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Scalar.Microscopic (scaledPackingTaper scaledPackingTaper_band packingTaper_window)
open private radialWindow packingPlateau from QG.Scalar.BlackHoles.Evaporation.Clock.ClockPackedVectorRetention
open private taper_memLp taper_integrable from QG.Scalar.BlackHoles.Evaporation.Clock.ClockTaperedRetention

namespace QG.Scalar.Evaporation.ClockAgeRetention

variable {s : IdleLaw.Setting} {H : Hilbert}

private theorem sub_sq_le {E : Type*} [SeminormedAddCommGroup E] (a b d : E) :
    ‖a - d‖ ^ 2 ≤ 2 * (‖a - b‖ ^ 2 + ‖b - d‖ ^ 2) := by
  have h : ‖a - d‖ ≤ ‖a - b‖ + ‖b - d‖ := by
    rw [← sub_add_sub_cancel a b d]
    exact norm_add_le _ _
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans (by nlinarith [sq_nonneg (‖a-b‖ - ‖b-d‖)])

private theorem transform_sub {u v : ℝ → H.E} (hu : Integrable u) (hv : Integrable v) (t : ℝ) :
    TerminalSpectatorTail.transform (u - v) t =
      TerminalSpectatorTail.transform u t - TerminalSpectatorTail.transform v t := by
  have hI (f : ℝ → H.E) (hf : Integrable f) :
      Integrable (fun k => cis (t*k) • f k) := by
    have hm : Continuous (fun k : ℝ => cis (t*k)) := by unfold cis; fun_prop
    exact hf.bdd_smul 1 hm.aestronglyMeasurable
      (ae_of_all _ fun k => (Complex.norm_exp_I_mul_ofReal _).le)
  simp only [TerminalSpectatorTail.transform, Pi.sub_apply, smul_sub,
    integral_sub (hI u hu) (hI v hv)]

/-- The taper consumes at most the squared spectral mass outside the
original packing plateau. -/
theorem taper_deficit_le (hs : 0 < reserve s) {u : ℝ → H.E} (hu : MemLp u 2 volume) :
    (∫ k, (1 - scaledPackingTaper s k ^ 2) * ‖u k‖ ^ 2) ≤
      ∫ k in (packingPlateau s)ᶜ, ‖u k‖ ^ 2 := by
  have hBase := hu.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)
  have hTaper := (taper_memLp hs hu).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)
  have hSub : Integrable (fun k => (1 - scaledPackingTaper s k ^ 2) * ‖u k‖ ^ 2) :=
    (hBase.sub hTaper).congr (ae_of_all _ fun k => by
      change ‖u k‖ ^ 2 - ‖scaledPackingTaper s k • u k‖ ^ 2 = _
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      ring)
  rw [← integral_indicator measurableSet_Icc.compl]
  apply integral_mono hSub (hBase.indicator measurableSet_Icc.compl)
  intro k
  by_cases hk : k ∈ packingPlateau s
  · have hOne : scaledPackingTaper s k = 1 := by
      have hEdge : k / reserve s ∈ Icc (4 / 5 : ℝ) (6 / 5) :=
        ⟨(le_div_iff₀ hs).2 hk.1, (div_le_iff₀ hs).2 hk.2⟩
      exact packingTaper_window.2.2.1 _ (by convert hEdge using 1; norm_num)
    have hn : k ∉ (packingPlateau s)ᶜ := fun h => h hk
    simp only [indicator_of_notMem hn, hOne, one_pow, sub_self, zero_mul, le_refl]
  · rw [indicator_of_mem hk]
    exact (mul_le_mul_of_nonneg_right (sub_le_self _ (sq_nonneg _)) (sq_nonneg _)).trans_eq
      (one_mul _)

private theorem taper_change {u : ℝ → H.E} (hs : 0 < reserve s) (hu : MemLp u 2 volume) :
    (∫ k, ‖ClockTaperedRetention.tapered s u k - u k‖ ^ 2) ≤
      ∫ k, (1 - scaledPackingTaper s k ^ 2) * ‖u k‖ ^ 2 := by
  have hI := ((taper_memLp hs hu).sub hu).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)
  have hQ := (hu.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)).sub
    ((taper_memLp hs hu).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0))
  change Integrable (fun k => ‖u k‖ ^ 2 - ‖ClockTaperedRetention.tapered s u k‖ ^ 2) at hQ
  have hQ' : Integrable (fun k => (1 - scaledPackingTaper s k ^ 2) * ‖u k‖ ^ 2) :=
    hQ.congr (ae_of_all _ fun k => by
      change ‖u k‖ ^ 2 - ‖scaledPackingTaper s k • u k‖ ^ 2 = _
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      ring)
  apply integral_mono hI hQ'
  intro k
  change ‖scaledPackingTaper s k • u k - u k‖ ^ 2 ≤
    (1 - scaledPackingTaper s k ^ 2) * ‖u k‖ ^ 2
  rw [show scaledPackingTaper s k • u k - u k = (scaledPackingTaper s k - 1) • u k by
    rw [sub_smul, one_smul], norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have h := (scaledPackingTaper_band s hs).2 k
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  nlinarith [mul_nonneg h.1 (sub_nonneg.mpr h.2)]

/-- An untapered comparison whose inverse transform is supported in
the original age window controls the omitted time energy. The only
additional cost is the original taper power loss. -/
theorem age_tail_le (hs : 0 < reserve s) {u v : ℝ → H.E}
    (hu : MemLp u 2 volume) (hv : MemLp v 2 volume) (hvI : Integrable v)
    (hage : ∀ᵐ t ∂volume.restrict (radialWindow s)ᶜ, TerminalSpectatorTail.transform v t = 0) :
    (∫ t in (radialWindow s)ᶜ,
      ‖TerminalSpectatorTail.transform (ClockTaperedRetention.tapered s u) t‖ ^ 2) ≤
      2 * ((∫ k, (1 - scaledPackingTaper s k ^ 2) * ‖u k‖ ^ 2) +
        ∫ k, ‖u k - v k‖ ^ 2) := by
  let w := ClockTaperedRetention.tapered s u
  have hU := taper_memLp hs hu
  have hWI := taper_integrable hs hu
  have hPl := ClockHilbertPlancherel.transform_plancherel (hU.sub hv) (hWI.sub hvI)
  have hD := hPl.1.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)
  have hd₁ := (hU.sub hu).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)
  have hd₂ := (hu.sub hv).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)
  calc
    _ = ∫ t in (radialWindow s)ᶜ, ‖TerminalSpectatorTail.transform (w - v) t‖ ^ 2 := by
      apply integral_congr_ae
      filter_upwards [hage] with t ht
      rw [transform_sub hWI hvI t, ht, sub_zero]
    _ ≤ ∫ t, ‖TerminalSpectatorTail.transform (w - v) t‖ ^ 2 :=
      setIntegral_le_integral hD (ae_of_all _ fun _ => sq_nonneg _)
    _ = ∫ k, ‖w k - v k‖ ^ 2 := hPl.2
    _ ≤ ∫ k, 2 * (‖w k - u k‖ ^ 2 + ‖u k - v k‖ ^ 2) :=
      integral_mono ((hU.sub hv).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0))
        ((hd₁.add hd₂).const_mul _) (fun k => sub_sq_le (w k) (u k) (v k))
    _ = 2 * ((∫ k, ‖w k - u k‖ ^ 2) + ∫ k, ‖u k - v k‖ ^ 2) := by
      rw [integral_const_mul]
      exact congrArg (2 * ·) (integral_add hd₁ hd₂)
    _ ≤ _ := by linarith [taper_change hs hu]

/-- The same bound applies to the literal recoil transform of a
comparison supported in the original age window. There is no spatial
localization requirement in this implication. -/
theorem age_tail_of_recoil (hs : 0 < reserve s) {u : ℝ → H.E}
    (hu : MemLp u 2 volume) {f : Four → H.E} (hf : Integrable f) (k : Space3)
    (hc : Continuous (ClockRecoilAge.spatialAtAge f k))
    (hI : Integrable (fun η => recoilFourier (H := H) f η k))
    (hLp : MemLp (fun η => recoilFourier (H := H) f η k) 2 volume)
    (hage : ∀ t ∉ radialWindow s, ∀ X, f (t, X) = 0) :
    (∫ t in (radialWindow s)ᶜ,
      ‖TerminalSpectatorTail.transform (ClockTaperedRetention.tapered s u) t‖ ^ 2) ≤
      2 * ((∫ η, (1 - scaledPackingTaper s η ^ 2) * ‖u η‖ ^ 2) +
        ∫ η, ‖u η - recoilFourier (H := H) f η k‖ ^ 2) := by
  apply age_tail_le hs hu hLp hI
  rw [ClockRecoilAge.transform_recoilFourier hf k hc hI]
  filter_upwards [ae_restrict_mem measurableSet_Icc.compl] with t ht
  unfold ClockRecoilAge.spatialAtAge
  simp [hage t ht]

end QG.Scalar.Evaporation.ClockAgeRetention
