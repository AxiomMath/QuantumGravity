import QG.Scalar.Measurements.Stations.Rays.StationCutMode

/-! The form identity and compact smooth tests in collar coordinates. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Interval Topology

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

theorem stationCollarForm {b d : ℝ} (hb : 0 < b) (hd : 0 < d)
    (m n : ℕ) {w f p g q F P u v : ℝ → ℝ}
    (h : StationCutRegular (b+d) u v) (hi : StationCutRegular b u v)
    (ho : StationCutRegular 1 (fun y => w y * u (b+d*(1-y)))
      (fun y => d * w y * v (b+d*(1-y))))
    (ha : StationCutRegular b f p) (he : StationCutRegular 1 g q)
    (hj : StationCutRegular (b+d) F P)
    (h₁ : ∀ x ∈ Ioo 0 b, F x = f x ∧ P x = p x)
    (h₂ : ∀ y ∈ Ioo (0:ℝ) 1, F (b+d*(1-y)) = w y * g y ∧
        P (b+d*(1-y)) = d⁻¹ * w y * q y) :
    (stationCutMode (b+d) n u v).form (stationCutMode (b+d) n F P) =
      (stationCutMode b n u v).form (stationCutMode b n f p) +
      (stationCutMode 1 m (fun y => w y * u (b+d*(1-y)))
        (fun y => d * w y * v (b+d*(1-y)))).form (stationCutMode 1 m g q) := by
  have hbd : 0 < b+d := add_pos hb hd
  have hb' : b < b+d := lt_add_of_pos_right b hd
  let A (x : ℝ) := F x * v x - P x * u x
  have hF : ContinuousOn F (Icc 0 (b+d)) := fun x hx =>
    (hj.1 x hx).continuousAt.continuousWithinAt
  have hu : ContinuousOn u (Icc 0 (b+d)) := fun x hx =>
    (h.1 x hx).continuousAt.continuousWithinAt
  have hA : ContinuousOn A (Icc 0 (b+d)) := (hF.mul h.2.2).sub (hj.2.2.mul hu)
  have hInner : IntervalIntegrable A volume 0 b :=
    (hA.mono (Icc_subset_Icc_right hb'.le)).intervalIntegrable_of_Icc hb.le
  have hOuter : IntervalIntegrable A volume b (b+d) :=
    (hA.mono (Icc_subset_Icc_left hb.le)).intervalIntegrable_of_Icc hb'.le
  rw [stationCutMode_form hbd n h hj, stationCutMode_form hb n hi ha,
    stationCutMode_form zero_lt_one m ho he]
  change (∫ x in (0 : ℝ)..b+d, A x) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals hInner hOuter]
  have hInnerEq : (∫ x in (0 : ℝ)..b, A x) = ∫ x in (0 : ℝ)..b, f x * v x - p x * u x := by
    apply intervalIntegral.integral_congr_Ioo_of_le hb.le
    intro x hx
    dsimp only [A]
    rw [(h₁ x hx).1, (h₁ x hx).2]
  have hChange :
      (∫ x in b..b+d, A x) = ∫ y in (0 : ℝ)..1, d * A (b+d*(1-y)) := by
    rw [intervalIntegral.integral_const_mul]
    have hc := intervalIntegral.smul_integral_comp_sub_mul (a := (0 : ℝ)) (b := 1) A d (b+d)
    simp only [smul_eq_mul, mul_one, mul_zero, sub_zero, add_sub_cancel_right] at hc
    have hAffine (y : ℝ) : b+d-d*y = b+d*(1-y) := by ring
    simpa only [hAffine] using hc.symm
  rw [hInnerEq, hChange]
  congr 1
  apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
  intro y hy
  dsimp only [A]
  rw [(h₂ y hy).1, (h₂ y hy).2]
  field_simp [hd.ne']

theorem stationCollarCompact {b d : ℝ} (hb : 0 < b) (hd : 0 < d)
    {w f p g q : ℝ → ℝ} (hw : ContDiff ℝ ∞ w) (hw₁ : ∀ y ≥ (3:ℝ)/4, w y = 1)
    (hf : ContDiff ℝ ∞ f) (hp : ContDiff ℝ ∞ p)
    (hg : ContDiff ℝ ∞ g) (hq : ContDiff ℝ ∞ q)
    (h₀ : ∃ ε > (0:ℝ), ∀ x < ε, f x = 0 ∧ p x = 0)
    (h₁ : ∃ ε > (0:ℝ), ∀ y < ε, g y = 0 ∧ q y = 0)
    (hR : ∃ t : ℝ, (∃ ε > (0:ℝ), ∀ x > b-ε, f x = t ∧ p x = 0) ∧
      ∃ ε > (0:ℝ), ∀ y > 1-ε, g y = t ∧ q y = 0) :
    ∃ F P : ℝ → ℝ, ContDiff ℝ ∞ F ∧ ContDiff ℝ ∞ P ∧ HasCompactSupport F ∧
      HasCompactSupport P ∧ tsupport F ⊆ Ioo 0 (b+d) ∧ tsupport P ⊆ Ioo 0 (b+d) ∧
      (∀ x ∈ Ioo 0 b, F x = f x ∧ P x = p x) ∧
      ∀ y ∈ Ioo (0:ℝ) 1, F (b+d*(1-y)) = w y * g y ∧
        P (b+d*(1-y)) = d⁻¹ * w y * q y := by
  obtain ⟨ε₀, hε₀, hLeft⟩ := h₀
  obtain ⟨ε₁, hε₁, hRight⟩ := h₁
  obtain ⟨t, ⟨εf, hεf, hRimLeft⟩, εg, hεg, hRimRight⟩ := hR
  let Y (x : ℝ) := (b+d-x)/d
  let A (x : ℝ) := (f x, p x)
  let B (x : ℝ) := (w (Y x) * g (Y x), d⁻¹ * w (Y x) * q (Y x))
  let H (x : ℝ) := if x ≤ b then A x else B x
  let F (x : ℝ) := (H x).1
  let P (x : ℝ) := (H x).2
  have hY : ContDiff ℝ ∞ Y := contDiff_const.sub contDiff_id |>.div_const d
  have hYb : Y b = 1 := by
    dsimp [Y]
    field_simp [hd.ne']
    ring
  have hA : ContDiff ℝ ∞ A := hf.prodMk hp
  have hB : ContDiff ℝ ∞ B :=
    ((hw.comp hY).mul (hg.comp hY)).prodMk ((contDiff_const.mul (hw.comp hY)).mul (hq.comp hY))
  have hH : ContDiff ℝ ∞ H := by
    rw [contDiff_iff_contDiffAt]
    intro x
    rcases lt_trichotomy x b with hxb | hEq | hbx
    · apply hA.contDiffAt.congr_of_eventuallyEq
      filter_upwards [Iio_mem_nhds hxb] with z hz
      have hz' : z < b := hz
      simp [H, hz'.le]
    · subst x
      have hT : Tendsto Y (𝓝 b) (𝓝 (Y b)) := hY.continuous.continuousAt
      have hYL : 1-εg < Y b := by rw [hYb]; linarith
      have hYW : (3:ℝ)/4 < Y b := by rw [hYb]; norm_num
      apply (contDiff_const : ContDiff ℝ ∞ (fun _ : ℝ => (t, (0 : ℝ)))).contDiffAt
        |>.congr_of_eventuallyEq
      filter_upwards [Ioi_mem_nhds (show b-εf < b by linarith),
        hT.eventually (Ioi_mem_nhds hYL), hT.eventually (Ioi_mem_nhds hYW)] with z hz hfz hwz
      by_cases hz' : z ≤ b
      · obtain ⟨he, hpz⟩ := hRimLeft z hz
        simp [H, hz', A, he, hpz]
      · have hwz' : (3:ℝ)/4 < Y z := hwz
        obtain ⟨he, hqz⟩ := hRimRight (Y z) hfz
        simp [H, hz', B, he, hqz, hw₁ (Y z) hwz'.le]
    · apply hB.contDiffAt.congr_of_eventuallyEq
      filter_upwards [Ioi_mem_nhds hbx] with z hz
      have hz' : b < z := hz
      simp [H, hz'.not_ge]
  let L := min (b/2) (ε₀/2)
  let R := b+d-d * min (1/2) (ε₁/2)
  have hL : 0 < L := lt_min (half_pos hb) (half_pos hε₀)
  have hLb : L < b := (min_le_left _ _).trans_lt (half_lt_self hb)
  have hLε : L < ε₀ := (min_le_right _ _).trans_lt (half_lt_self hε₀)
  have hδ : 0 < min (1/2) (ε₁/2) := lt_min (by norm_num) (half_pos hε₁)
  have hRb : b < R := by
    have hbound : d * min (1/2) (ε₁/2) ≤ d * (1/2) :=
      mul_le_mul_of_nonneg_left (min_le_left _ _) hd.le
    dsimp [R]
    linarith
  have hRd : R < b+d := sub_lt_self _ (mul_pos hd hδ)
  have hZero (x : ℝ) (hx : x ∉ Icc L R) : H x = (0, 0) := by
    rcases not_and_or.mp (show ¬ (L ≤ x ∧ x ≤ R) from hx) with hxl | hxr
    · have hxl' := lt_of_not_ge hxl
      obtain ⟨hfz, hpz⟩ := hLeft x (hxl'.trans hLε)
      simp [H, (hxl'.trans hLb).le, A, hfz, hpz]
    · have hxr' := lt_of_not_ge hxr
      have hYε : Y x < ε₁ := by
        dsimp [Y]
        apply (div_lt_iff₀ hd).2
        have hbound : d * min (1/2) (ε₁/2) ≤ d * (ε₁/2) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) hd.le
        dsimp [R] at hxr'
        nlinarith
      obtain ⟨hgz, hqz⟩ := hRight (Y x) hYε
      simp [H, (hRb.trans hxr').not_ge, B, hgz, hqz]
  have hSupports : tsupport F ⊆ Icc L R ∧ tsupport P ⊆ Icc L R := by
    constructor <;> apply closure_minimal _ isClosed_Icc
    · intro x hx
      by_contra hout
      exact hx (congrArg Prod.fst (hZero x hout))
    · intro x hx
      by_contra hout
      exact hx (congrArg Prod.snd (hZero x hout))
  have hInside : Icc L R ⊆ Ioo 0 (b+d) := fun _ hx => ⟨hL.trans_le hx.1, hx.2.trans_lt hRd⟩
  refine ⟨F, P, hH.fst, hH.snd,
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport F) hSupports.1,
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport P) hSupports.2,
    hSupports.1.trans hInside, hSupports.2.trans hInside, ?_, ?_⟩
  · intro x hx
    simp [F, P, H, hx.2.le, A]
  · intro y hy
    have hx : b < b+d*(1-y) := lt_add_of_pos_right b (mul_pos hd (sub_pos.mpr hy.2))
    have hYx : Y (b+d*(1-y)) = y := by
      dsimp [Y]
      field_simp [hd.ne']
      ring
    simp [F, P, H, hx.not_ge, B, hYx]

end QG.Scalar.Measurements.Stations
