import QG.Scalar.BlackHoles.Barriers.Apertures.ApertureEndpoint
import QG.Scalar.BlackHoles.Barriers.Apertures.TravelLight
import QG.Scalar.BlackHoles.Barriers.Apertures.AperturePersistence
import QG.Scalar.BlackHoles.Barriers.Apertures.Evaporation

/-! Unique endpoints for the actual measured centre and prompt fraction. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel
open QG.ScalarModel.BH (Barrier Tag r total prompt M)
open QG.Canonical.BH (Pair Analysis Concentration Zstar Mstar mf endpoints)
open QG.Canonical.Aperture (Family Travel massRange lightSource)
open scoped Topology

namespace QG.Scalar.Barriers

variable {c : Constants} {x : Realized c} {w : Field x} {J : ℝ} {f : Factors x}
variable {F : Barrier} {E : Family F} {a : Pair J} {d : QG.Canonical.BH.HighClock x f J}

theorem aperture_measured_center_ratio (Y : Analysis w a d) (i : Bool) :
    Tendsto (fun R => Y.center i R / R) atTop (𝓝 1) := by
  have ho : rapid atTop id (fun R => Y.center i R - R) := Y.origin i
  obtain ⟨B, hB, htail⟩ := ho 1 zero_lt_one
  have hlim : Tendsto (fun R : ℝ => B/R) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hlim
  filter_upwards [htail, eventually_ge_atTop (1:ℝ)] with R h hR
  have hp := zero_lt_one.trans_le hR
  simp only [id_eq, Real.rpow_neg_one, abs_inv, abs_of_pos hp] at h
  have hsmall : |Y.center i R - R| ≤ B :=
    h.trans (mul_le_of_le_one_right hB.le (inv_le_one_of_one_le₀ hR))
  rw [Real.dist_eq, show Y.center i R / R - 1 = (Y.center i R - R)/R by field_simp,
    abs_div, abs_of_pos hp]
  exact div_le_div_of_nonneg_right hsmall hp.le

theorem aperture_measured_prompt_limit (Y : Analysis w a d) (i : Bool)
    (hY : Concentration Y) : Tendsto (Zstar Y i) atTop (𝓝 (1-mf a i)) := by
  have hcenter := aperture_measured_center_ratio Y i
  have hdiv := (hY i).1.div hcenter (by norm_num)
  rw [div_one] at hdiv
  have hl : Tendsto (fun R => 1 - (Mstar Y i R / R)/(Y.center i R / R)) atTop
      (𝓝 (1-mf a i)) := tendsto_const_nhds.sub hdiv
  refine hl.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ), hcenter.eventually (Ioi_mem_nhds zero_lt_one)]
    with R hR hc
  change 0 < Y.center i R / R at hc
  have he : 0 < Y.center i R := (div_pos_iff_of_pos_right hR).mp hc
  change 1 - (Mstar Y i R / R)/(Y.center i R / R) = Zstar Y i R
  unfold Mstar
  field_simp
  ring

theorem aperture_measured_prompt (Y : Analysis w a d) (i : Bool)
    (hY : Concentration Y) :
    ∀ᶠ R in atTop, Zstar Y i R ∈ Icc (0:ℝ) (1/16) := by
  obtain ⟨hlo, hhi⟩ := mf_bounds a i
  have hn : Ioo (0:ℝ) (1/16) ∈ 𝓝 (1-mf a i) :=
    Ioo_mem_nhds (by linarith) (by linarith)
  exact ((aperture_measured_prompt_limit Y i hY).eventually hn).mono
    (fun _ h => Ioo_subset_Icc_self h)

theorem aperture_measured_center_band (Y : Analysis w a d) (i : Bool) :
    ∀ᶠ R in atTop, d.s.floor ≤ Y.index i R ∧ Y.center i R ∈ massRange (Y.index i R) := by
  filter_upwards [Y.trigger i] with R h
  have hact : d.s.χ (Y.index i R) (Y.center i R) ≠ 0 := h.1
  have hf : d.s.floor ≤ Y.index i R :=
    le_of_not_gt (fun hlt => hact (congrFun (d.s.inactive.1 _ hlt) _))
  have hmem := (d.s.support _).2.1 (subset_tsupport _ hact)
  have hr : 0 < r (Y.index i R) := by unfold r; positivity
  exact ⟨hf, ⟨by linarith [hmem.1], by linarith [hmem.2]⟩⟩

theorem aperture_measured_time_scale (Y : Analysis w a d) (i : Bool) {T : ℝ} (hT : 0 < T) :
    ∀ᶠ R in atTop, 0 < R ∧ R^(3/2:ℝ)/64 ≤ T*R^3 ∧
      (Y.center i R)^(5/2:ℝ) ≤ T*R^3 := by
  have hc := aperture_measured_center_ratio Y i
  filter_upwards [eventually_ge_atTop (1:ℝ), Real.tendsto_sqrt_atTop.eventually_ge_atTop (8/T),
    hc.eventually (Ioo_mem_nhds (show (0:ℝ) < 1 by norm_num)
      (show (1:ℝ) < 2 by norm_num))] with R hR hRoot hcR
  have hp := zero_lt_one.trans_le hR
  rcases hcR with ⟨hcPos, hcUpper⟩
  change 0 < Y.center i R / R at hcPos
  change Y.center i R / R < 2 at hcUpper
  have hcenter : Y.center i R ≤ 2*R := ((div_lt_iff₀ hp).mp hcUpper).le
  have hnonneg : 0 ≤ Y.center i R := ((div_pos_iff_of_pos_right hp).mp hcPos).le
  have h8 : 8 ≤ T * Real.sqrt R := by
    rw [mul_comm]
    exact (div_le_iff₀ hT).mp hRoot
  have hpower : R^(5/2:ℝ) * Real.sqrt R = R^3 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hp,
      show (5/2:ℝ) + 1/2 = ((3:ℕ):ℝ) by norm_num, Real.rpow_natCast]
  have ht : 8*R^(5/2:ℝ) ≤ T*R^3 := calc
    _ ≤ (T * Real.sqrt R)*R^(5/2:ℝ) := mul_le_mul_of_nonneg_right h8 (by positivity)
    _ = _ := by rw [← hpower]; ring
  have h2 : (2:ℝ)^(5/2:ℝ) ≤ 8 := calc
    _ ≤ (2:ℝ)^((3:ℕ):ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    _ = _ := by rw [Real.rpow_natCast]; norm_num
  refine ⟨hp, ?_, ?_⟩
  · have h₁ : R^(3/2:ℝ) ≤ R^(5/2:ℝ) := Real.rpow_le_rpow_of_exponent_le hR (by norm_num)
    have h₂ : R^(3/2:ℝ)/64 ≤ R^(3/2:ℝ) := div_le_self (by positivity) (by norm_num)
    exact (h₂.trans h₁).trans ((le_mul_of_one_le_left (by positivity) (by norm_num)).trans ht)
  · calc
      _ ≤ (2*R)^(5/2:ℝ) := Real.rpow_le_rpow hnonneg hcenter (by norm_num)
      _ ≤ 8*R^(5/2:ℝ) := by rw [Real.mul_rpow (by norm_num) hp.le]; gcongr
      _ ≤ _ := ht

theorem aperture_index_tendsto (Y : Analysis w a d) (i : Bool) :
    Tendsto (Y.index i) atTop atTop := by
  apply tendsto_atTop.2
  intro n
  have hr : 0 < r n := by unfold r; positivity
  filter_upwards [aperture_measured_center_band Y i,
    (aperture_measured_center_ratio Y i).eventually (lt_mem_nhds (by norm_num : (1:ℝ)/2 < 1)),
    eventually_ge_atTop (5*r n)] with R h hc hR
  have hR₀ : 0 < R := (by positivity : 0 < 5*r n).trans_le hR
  have he := (lt_div_iff₀ hR₀).mp (show 1/2 < Y.center i R / R from hc)
  by_contra! hj
  have hj' : r (Y.index i R) < r n := pow_lt_pow_right₀ (by norm_num : (1:ℝ) < 2) hj
  linarith only [he, h.2.2, hj', hR, hr]

theorem aperture_measured_light (Y : Analysis w a d) (b : Travel E d.s) (i : Bool)
    (hY : Concentration Y) :
    ∀ᶠ R in atTop, let f := lightSource b (Y.center i R) (Zstar Y i R)
                   0 < Y.center i R ∧ 0 < Mstar Y i R ∧ Integrable f ∧
                     (∀ q, 0 ≤ f q) ∧ (∫ q, f q) ≤ Y.center i R / Mstar Y i R - 0.97 := by
  filter_upwards [aperture_measured_center_band Y i, aperture_measured_prompt Y i hY,
    (aperture_index_tendsto Y i).eventually
      (travel_band_eventually b)] with R ⟨hf, hc⟩ hz hb
  let l : Tag := (Y.index i R, Y.center i R, Zstar Y i R, 0, 0, true, true)
  have hl : QG.Canonical.BH.valid d.s l := ⟨hf, hc, ⟨hz.1, by linarith [hz.2]⟩⟩
  have hp : prompt l = Zstar Y i R := min_eq_left hz.2
  have hM : M l = Mstar Y i R := by simp only [M, hp, Mstar]; rfl
  obtain ⟨he, _, hm, _⟩ := label_factors hl
  obtain ⟨hn, hi, hmass, _⟩ := travel_light b hl (hb _ hc)
  have heq : total l = Y.center i R := rfl
  change ∀ q, 0 ≤ lightSource b (total l) (prompt l) q at hn
  change Integrable (lightSource b (total l) (prompt l)) at hi
  change (∫ q, lightSource b (total l) (prompt l) q) ≤ total l / M l - 0.97 at hmass
  rw [heq, hp] at hn hi
  rw [heq, hp, hM] at hmass
  rw [heq] at he
  rw [hM] at hm
  exact ⟨he, hm, hi, hn, hmass⟩

/-- The endpoint relation used by angular packets has a unique solution on
every supplied travel law. Only concentration is required of the analysis. -/
theorem aperture_measured_endpoints (Y : Analysis w a d) (b : Travel E d.s) (i : Bool)
    (hY : Concentration Y)
    {T : ℝ} (hT : 0 < T) :
    ∀ᶠ R in atTop, ∀ v, ∃! y, endpoints Y b i R (T*R^3) v y := by
  filter_upwards [aperture_measured_light Y b i hY, aperture_measured_time_scale Y i hT]
    with R ⟨he, hm, hi, hn, hmass⟩ ⟨hR, hlo, hhi⟩
  intro v
  exact aperture_endpoints_unique_of_reference_le Y b i R _ v hR he hm hi hn
    (hmass.trans (by linarith)) hlo hhi

end QG.Scalar.Barriers
