import QG.Scalar.Measurements.Stations.Waves.StationWaveSignal
import QG.Scalar.Fields.Flight.Optics.FlightRadialCore

/-! A smooth radial test inside the window gives the same signal. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open QG.Scalar.Fields Filter MeasureTheory Set
open scoped ContDiff ENNReal

set_option autoImplicit false

/-- Restrict a radial representative to the part of the positive axis used by the window. -/
theorem stationWaveSignal_restrict {l d : ℝ} {χ₀ : ℝ × ℝ → ℝ} (h : StationWaveWindow 0 l d χ₀)
    (y : flightRadialCore) :
    ∃ f : ℝ → ℂ, ContDiff ℝ ∞ f ∧ tsupport f ⊆ Ioo 0 d ∧
      Real.sqrt (∫ r : ℝ, ‖f r‖^2) ≤ ‖y‖ ∧
      ∀ (W : ℝ × ℝ → ℝ) (n : ℤ),
        stationWaveSignal l χ₀ W n y.val = stationWaveSignal l χ₀ W n f := by
  obtain ⟨g, hg, hgCompact, hgZero, hRep⟩ := y.property
  let K := Prod.snd '' tsupport χ₀ ∩ (tsupport g ∩ Ici 0)
  have hK : IsCompact K :=
    (h.compact.image continuous_snd).inter_right ((isClosed_tsupport g).inter isClosed_Ici)
  have hKInside : K ⊆ Ioo 0 d := by
    rintro r ⟨⟨p, hp, rfl⟩, hgP, hr⟩
    have hp₀ : 0 < p.2 :=
      lt_of_le_of_ne hr (fun he => hgZero (he.symm ▸ hgP))
    have hWin := h.support p hp
    refine ⟨hp₀, ?_⟩
    linarith only [hWin.1, hWin.2.2]
  obtain ⟨L, hL, hKL, hLInside⟩ := exists_compact_between hK isOpen_Ioo hKInside
  obtain ⟨η, hη, hRange, hSupp, hOne⟩ := exists_contDiff_support_eq_eq_one_iff
    (n := (⊤ : ℕ∞)) isOpen_interior hK.isClosed hKL
  have hηSupp : tsupport η ⊆ L := by
    change closure (Function.support η) ⊆ L
    rw [hSupp]
    exact closure_minimal interior_subset hL.isClosed
  let f (r : ℝ) : ℂ := η r • g r
  have hf : ContDiff ℝ ∞ f := hη.smul hg
  have hfCompact : HasCompactSupport f := hgCompact.mono (Function.support_smul_subset_right η g)
  have hfInside : tsupport f ⊆ Ioo 0 d :=
    (tsupport_smul_subset_left η g).trans (hηSupp.trans hLInside)
  have hgLp : MemLp g 2 volume := hg.continuous.memLp_of_hasCompactSupport hgCompact
  have hfLp : MemLp f 2 volume := hf.continuous.memLp_of_hasCompactSupport hfCompact
  have hgNorm : Real.sqrt (∫ r : ℝ, ‖g r‖^2) = ‖y‖ := by
    change _ = ‖y.val‖
    rw [Lp.norm_def, eLpNorm_congr_ae hRep, toReal_eLpNorm,
      lpNorm_eq_integral_norm_rpow_toReal (by norm_num) ENNReal.ofNat_ne_top hgLp.aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.sqrt_eq_rpow, one_div]
  refine ⟨f, hf, hfInside, ?_, ?_⟩
  · rw [← hgNorm]
    apply Real.sqrt_le_sqrt
    refine integral_mono_ae (hfLp.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0))
      (hgLp.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)) (.of_forall fun r => ?_)
    have hηr := hRange (mem_range_self r)
    have hBound : ‖f r‖ ≤ ‖g r‖ := by
      change ‖η r • g r‖ ≤ ‖g r‖
      rw [norm_smul, Real.norm_of_nonneg hηr.1]
      exact mul_le_of_le_one_left (norm_nonneg _) hηr.2
    exact pow_le_pow_left₀ (norm_nonneg _) hBound 2
  intro W n
  unfold stationWaveSignal
  apply intervalIntegral.integral_congr
  intro s _
  apply integral_congr_ae
  filter_upwards [hRep] with r hr
  rw [hr]
  by_cases hr₀ : 0 < r
  · by_cases hχ : χ₀ (s,r) = 0
    · simp [stationWaveLoad, hχ]
    by_cases hgr : g r = 0
    · simp [f, hgr]
    have hMem : r ∈ K :=
      ⟨⟨(s,r), subset_tsupport χ₀ hχ, rfl⟩, subset_tsupport g hgr, hr₀.le⟩
    simp [f, (hOne r).mp hMem]
  · simp [stationWaveLoad, hr₀]

end QG.Scalar.Measurements.Stations
