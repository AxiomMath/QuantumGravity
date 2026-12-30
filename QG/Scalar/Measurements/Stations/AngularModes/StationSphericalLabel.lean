import QG.Scalar.Fields.Returns.Laws.ClosingPulse
import QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalModePotentials
import QG.Scalar.BlackHoles.Barriers.Apertures.AperturePortNormDomain
import QG.Scalar.BlackHoles.Barriers.Apertures.Modes

/-! Smooth radial tests of one angular mode are amplitudes of Schwartz labels. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null
open QG.Scalar.Barriers (modes)
open scoped ContDiff Topology

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

open QG.Scalar.Barriers (aperture_mode_valid)
open private aperture_mode_screen from QG.Scalar.BlackHoles.Barriers.Apertures.AperturePortNormDomain
open private angularFiber_contDiffAt from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalModePotentials

theorem stationSpherical_label (c : Constants) (j : ModeIndex) {v : ℝ → ℂ}
    (hv : ContDiff ℝ ∞ v) (hc : HasCompactSupport v) (hs : tsupport v ⊆ Ioi 0) :
    Annular (BH.mode modes j v) ∧ ∃ z : Label, amplitude c.hbar z = BH.mode modes j v := by
  let K := tsupport v ∪ {(1 : ℝ)}
  have hCompact : IsCompact K := hc.union isCompact_singleton
  have hOne : (1 : ℝ) ∈ Ioi 0 := mem_Ioi.mpr zero_lt_one
  have hPositive : K ⊆ Ioi (0 : ℝ) := union_subset hs (singleton_subset_iff.mpr hOne)
  have hNonempty : K.Nonempty := ⟨1,Or.inr rfl⟩
  obtain ⟨a,ha⟩ := hCompact.exists_isLeast hNonempty
  obtain ⟨b,hb⟩ := hCompact.exists_isGreatest hNonempty
  have haPos : 0 < a := hPositive ha.1
  have hab : a < b + 1 := (ha.2 hb.1).trans_lt (lt_add_of_pos_right b zero_lt_one)
  have hSupp : tsupport v ⊆ Icc a (b+1) := fun _ hr =>
    ⟨ha.2 (Or.inl hr),(hb.2 (Or.inl hr)).trans (le_add_of_nonneg_right zero_le_one)⟩
  have hZero (k : Space3) (hk : ‖k‖ ∉ Icc a (b+1)) : BH.mode modes j v k = 0 := by
    have hv₀ := image_eq_zero_of_notMem_tsupport (fun h => hk (hSupp h))
    funext i
    simp only [BH.mode,hv₀,zero_mul,zero_div,Pi.zero_apply]
  have hSmooth (i : Component) : ContDiff ℝ ∞ (fun k => BH.mode modes j v k i) := by
    apply contDiff_iff_contDiffAt.mpr
    intro k
    by_cases hk : k = 0
    · subst k
      apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
      have hNear : ∀ᶠ q : Space3 in 𝓝 0, ‖q‖ < a :=
        (isOpen_lt continuous_norm continuous_const).eventually_mem
          (show ‖(0 : Space3)‖ < a by simpa only [norm_zero] using haPos)
      filter_upwards [hNear] with q hq
      simp only [hZero q (fun h => (not_le_of_gt hq) h.1),Pi.zero_apply]
    · have hNorm : ContDiffAt ℝ ∞ (fun q : Space3 => ‖q‖) k := contDiffAt_norm ℝ hk
      have hDir : ContDiffAt ℝ ∞ (fun q : Space3 => ‖q‖⁻¹ • q) k :=
        (hNorm.inv (norm_ne_zero_iff.mpr hk)).smul contDiffAt_id
      have hDir₀ : ‖k‖⁻¹ • k ≠ 0 := smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr hk)) hk
      have hAngular :
          ContDiffAt ℝ ∞ (fun q : Space3 => (BH.angularFiber modes j (‖q‖⁻¹ • q) i : ℂ)) k :=
        Complex.ofRealCLM.contDiff.contDiffAt.comp k
          ((angularFiber_contDiffAt modes j i hDir₀).comp k
            (f := fun q : Space3 => ‖q‖⁻¹ • q) hDir)
      have hDen : ContDiffAt ℝ ∞ (fun q : Space3 => ((‖q‖⁻¹ : ℝ) : ℂ)) k :=
        Complex.ofRealCLM.contDiff.contDiffAt.comp k (hNorm.inv (norm_ne_zero_iff.mpr hk))
      have hRad : ContDiffAt ℝ ∞ (fun q : Space3 => v ‖q‖) k := hv.contDiffAt.comp k hNorm
      simpa only [BH.mode,div_eq_mul_inv,Complex.ofReal_inv] using (hRad.mul hAngular).mul hDen
  have hAnn : Annular (BH.mode modes j v) :=
    ⟨aperture_mode_valid modes j (hv.continuous.memLp_of_hasCompactSupport hc),
      fun i n => (hSmooth i).of_le (by simp),⟨a,b+1,haPos,hab,hZero⟩⟩
  exact ⟨hAnn,QG.Scalar.Fields.annularAmplitude_exists_label c.quantum hAnn
    (aperture_mode_screen modes j v)⟩

end QG.Scalar.Measurements.Stations
