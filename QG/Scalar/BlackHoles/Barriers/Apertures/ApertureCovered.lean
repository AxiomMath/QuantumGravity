import QG.Scalar.BlackHoles.Barriers.Apertures.ApertureCover
import QG.Scalar.BlackHoles.Barriers.Apertures.ApertureCoverScales

/-! Inclusion of the physical apertures through both changes of frequency unit. -/

noncomputable section
open Filter Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null
open QG.Canonical.Aperture (Family Covered chartBand massRange supportWindow growth_pos)
open scoped Classical

namespace QG.Scalar.Barriers

private theorem scaled_frequency_band {b w a k : ℝ} (hb : 0 < b) (hw : 0 < w)
    (ha : a ∈ Icc b⁻¹ b) (hk : k ∈ Icc w⁻¹ w) : a*k ∈ Icc (b*w)⁻¹ (b*w) := by
  have ha₀ := (inv_pos.mpr hb).le.trans ha.1
  have hk₀ := (inv_pos.mpr hw).le.trans hk.1
  exact ⟨by simpa only [mul_inv] using mul_le_mul ha.1 hk.1 (inv_nonneg.mpr hw.le) ha₀,
    mul_le_mul ha.2 hk.2 hk₀ hb.le⟩

private theorem frequency_band_mono {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    Icc a⁻¹ a ⊆ Icc b⁻¹ b :=
  Icc_subset_Icc (inv_anti₀ ha hab) hab

private theorem cover_physical_width {R c : ℝ} (hG : 64 ≤ growth R) (hc : 0 ≤ c)
    (hcR : growth c ≤ 2*growth R) : 16*(2*(growth c)^6) ≤ (growth R)^12 := by
  let g := growth R
  have hg : 0 ≤ g := by linarith only [hG]
  have hpow : (2048 : ℝ) ≤ g^6 := (by norm_num : (2048 : ℝ) ≤ 64^6).trans
    (pow_le_pow_left₀ (by norm_num) hG _)
  calc
    _ ≤ 16*(2*(2*g)^6) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (growth_pos hc).le hcR _) (by norm_num)) (by norm_num)
    _ = 2048*g^6 := by ring
    _ ≤ g^6*g^6 := mul_le_mul_of_nonneg_right hpow (pow_nonneg hg _)
    _ = _ := by change _ = g^12; ring

private theorem cover_chart_width {R r₀ : ℝ} (hG : 64 ≤ growth R)
    (hr : growth R/2 ≤ growth r₀) : 16*(2*(growth R)^12) ≤ (growth r₀)^16 := by
  let g := growth R
  have hg : 0 ≤ g := by linarith only [hG]
  have hpow : 32 * (2 : ℝ)^16 ≤ g^4 := (by norm_num : 32 * (2 : ℝ)^16 ≤ 64^4).trans
    (pow_le_pow_left₀ (by norm_num) hG _)
  calc
    16*(2*g^12) = 32*g^12 := by ring
    _ ≤ g^16 / (2:ℝ)^16 := by
      apply (le_div_iff₀ (by norm_num : 0 < (2:ℝ)^16)).mpr
      calc
        _ = (32*(2:ℝ)^16)*g^12 := by ring
        _ ≤ g^4*g^12 := mul_le_mul_of_nonneg_right hpow (pow_nonneg hg _)
        _ = _ := by ring
    _ = (g/2)^16 := by rw [div_pow]
    _ ≤ _ := pow_le_pow_left₀ (by positivity) hr _

private theorem cover_degree {R : ℝ} {j n : ℕ} (hR : 0 < R) (hlog : 4 ≤ Real.log R)
    (hj : active R j) (hn : (n : ℝ) < Real.sqrt (Real.log (r j))) : n ≤ ⌊Real.log R⌋₊ := by
  have hr : 0 < r j := by unfold r; positivity
  have hj' : r j ≤ 4*R := hj.2
  have hlogr := Real.log_le_log hr hj'
  rw [Real.log_mul (by norm_num : (4:ℝ) ≠ 0) hR.ne'] at hlogr
  have hlog₄ : Real.log 4 ≤ 3 := by
    simpa only [show (4:ℝ)-1 = 3 by norm_num] using
      Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)
  have hlog₀ : 0 ≤ Real.log R := by linarith only [hlog]
  have hsq : Real.log (r j) ≤ (Real.log R)^2 := by
    nlinarith only [hlogr, hlog₄, hlog, mul_nonneg
      (show 0 ≤ Real.log R - 4 by linarith only [hlog]) hlog₀]
  exact Nat.le_floor (hn.le.trans ((Real.sqrt_le_left hlog₀).mpr hsq))

/-- Every canonical count cover works uniformly at every active valid label
once the original scale is sufficiently large. -/
theorem aperture_eventually_covered {F : Barrier} (E : Family F) (s : Schedule) (hm : E.Margins s) :
    ∀ᶠ R in atTop, ∀ (A : Cover R) (l : Tag), QG.Canonical.BH.valid s l → active R l.1 →
      Covered E R A l := by
  filter_upwards [eventually_ge_atTop (256 : ℝ), cover_growth_tendsto.eventually_ge_atTop 64,
    Real.tendsto_log_atTop.eventually_ge_atTop 4] with R hR hG hlog
  intro A l hv hj
  have hR₀ : 0 < R := by linarith only [hR]
  have hc := cover_total_band hR₀ hj hv.2.1
  have hc₀ : 0 ≤ total l := (show 0 ≤ R/10 by positivity).trans hc.1
  have hgc₀ := growth_pos hc₀
  have hM := cover_label_mass_band hR₀ hv hj
  have hM₀ : 0 < M l := (show 0 < R/16 by positivity).trans_le hM.1
  have hcg := cover_growth_band hR hG (show total l ∈ Icc (R/16) (16*R) from
    ⟨by linarith only [hR, hc.1], by linarith only [hR, hc.2]⟩)
  have hrg := cover_growth_band hR hG (show r l.1 ∈ Icc (R/16) (16*R) from
    ⟨by linarith only [hR, hj.1], by linarith only [hR, hj.2]⟩)
  have hRM : R / M l ∈ Icc (16 : ℝ)⁻¹ 16 := by
    refine ⟨(le_div_iff₀ hM₀).mpr ?_, (div_le_iff₀ hM₀).mpr ?_⟩
    · norm_num at *; linarith only [hM.2]
    · linarith only [hM.1]
  have hrR : r l.1 / R ∈ Icc (16 : ℝ)⁻¹ 16 := by
    refine ⟨(le_div_iff₀ hR₀).mpr ?_, (div_le_iff₀ hR₀).mpr ?_⟩
    · norm_num at *; linarith only [hR, hj.1]
    · linarith only [hR, hj.2]
  have hMargins := hm l.1 hv.1 (total l) hv.2.1
  intro m hi
  have hdeg : (m.degree : ℝ) < Real.sqrt (Real.log (r l.1)) := hMargins.2.2.2.2.2 (spin m) hi
  have hmem := (A.full m).mpr (cover_degree hR₀ hlog hj hdeg)
  refine ⟨hmem, ?_, ?_⟩
  · intro k hk hk₀
    have hσ : k ∈ tsupport (E.design (total l)).σ := tsupport_mul_subset_left hk
    have hband := hMargins.2.2.2.1 ⟨hσ, hk₀⟩
    have hwidth := cover_physical_width hG hc₀ hcg.2
    rw [cover_plateau_eq_inverse, show R*(k/M l) = (R/M l)*k by ring]
    exact frequency_band_mono (by positivity : 0 < 16*(2*(growth (total l))^6)) hwidth
      (scaled_frequency_band (by norm_num) (by positivity) hRM hband)
  · intro k hk
    have hband := (A.aperture m hmem).2.2.2 hk
    have hwidth := cover_chart_width hG hrg.1
    rw [chartBand, mul_div_cancel_left₀ _ hM₀.ne', cover_plateau_eq_inverse,
      show r l.1*(k/R) = (r l.1/R)*k by ring]
    exact frequency_band_mono (by positivity : 0 < 16*(2*(growth R)^12)) hwidth
      (scaled_frequency_band (by norm_num) (by positivity) hrR hband)

end QG.Scalar.Barriers
