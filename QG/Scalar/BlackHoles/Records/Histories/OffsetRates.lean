import QG.Canonical.BlackHoles.BareSource
import QG.Canonical.BlackHoles.Driven
import QG.Scalar.BlackHoles.Records.Histories.Timing
import QG.Scalar.BlackHoles.Records.Histories.Mesh
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The scalar error and count budget for the offset window. -/

noncomputable section

open Filter

namespace QG.Scalar.Records

open QG.ScalarModel QG.ScalarModel.BH
open QG.ScalarModel.BH.Driven (Mesh gap guideWidth loadTime width)
open QG.Canonical.BH.Driven (startLevel)

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {b : Radius}

/-- The calibrated bare hard mass at the later mark supplies a quadratic
budget for the rounded start level on both launches. -/
theorem eventually_startLevel_budget (B : QG.Canonical.BH.System w f J F)
    (hb : QG.Canonical.BareSource.Calibration B b) (d : Mesh) :
    ∃ C > (0 : ℝ), ∀ᶠ R : ℝ in atTop, ∀ i : Bool,
      1 + (startLevel d B i R : ℝ) ≤ C * R ^ 2 := by
  rcases hb with ⟨M⟩
  obtain ⟨l, hl, C, hC, hmass⟩ := M.masses
  have hd := d.positive.2.1
  refine ⟨C / d.δ + 2, add_pos (div_pos (hl.trans hC) hd) (by norm_num), ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), hmass] with R hR hmass
  intro i
  have hRpos : 0 < R := zero_lt_one.trans_le hR
  let m := QG.Canonical.BH.means B i R (loadTime R)
  have hm : l * R ≤ m ∧ m ≤ C * R := hmass i true
  have hgap : 0 < gap d R := div_pos hd hRpos
  have hround := (abs_le.mp (nearest (m / gap d R)
    (div_nonneg ((mul_pos hl hRpos).le.trans hm.1) hgap.le))).2
  have hcount : (startLevel d B i R : ℝ) ≤ m / gap d R + 1 / 2 := by
    change (ScalarModel.BH.Driven.nearest (m / gap d R) : ℝ) ≤ _
    linarith
  have hscaled : m / gap d R ≤ (C / d.δ) * R ^ 2 := by
    calc
      _ ≤ (C * R) / gap d R := div_le_div_of_nonneg_right hm.2 hgap.le
      _ = (C / d.δ) * R ^ 2 := by
        rw [gap]
        field_simp
  have hsquare : (1 : ℝ) ≤ R ^ 2 := by nlinarith
  have hconstant : (3 / 2 : ℝ) ≤ 2 * R ^ 2 := by linarith
  calc
    _ ≤ (3 / 2 : ℝ) + (C / d.δ) * R ^ 2 := by linarith
    _ ≤ _ := by rw [add_mul]; linarith

/-- The Taylor error is below one and obeys the required weighted rate
uniformly over all start levels in a quadratic budget. -/
theorem eventually_offset_rates_of_budget (d : Mesh) {C ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R : ℝ in atTop,
      Real.exp 2 ≤ R ∧ 1 < guideWidth d R * gap d R ∧
        let error := 3 * (width R / guideWidth d R) ^ 3
        0 ≤ error ∧ error < 1 ∧
          ∀ s₀ : ℕ, 1 + (s₀ : ℝ) ≤ C * R ^ 2 →
            (1 + (s₀ : ℝ)) * error ≤ R ^ (-3 + ε) := by
  let a : ℝ := 93 / 16 + 3 * d.ζ / 2
  have hζ := d.positive.2.2.1.1
  have ha : 0 < a := by dsimp [a]; linarith
  have hdiff : 0 < a - 5 + ε := by dsimp [a]; linarith
  have hsmall := (tendsto_rpow_neg_atTop ha).const_mul (3 : ℝ)
  rw [mul_zero] at hsmall
  have hlarge : ∀ᶠ R : ℝ in atTop, 3 * C ≤ R ^ (a - 5 + ε) :=
    (tendsto_rpow_atTop hdiff).eventually (eventually_ge_atTop (3 * C))
  filter_upwards [eventually_ge_atTop (Real.exp 2), eventually_guideWidth_gap d,
    hsmall.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num)), hlarge]
    with R hR hgap hsmall hlarge
  refine ⟨hR, hgap, ?_⟩
  have hRpos : 0 < R := (Real.exp_pos _).trans_le hR
  have he : 3 * (width R / guideWidth d R) ^ 3 = 3 * R ^ (-a) := by
    rw [width, guideWidth, ← Real.rpow_sub hRpos, ← Real.rpow_mul_natCast hRpos.le]
    congr 2
    dsimp [a]
    ring
  rw [he]
  have he' : 0 ≤ 3 * R ^ (-a) := by positivity
  refine ⟨he', hsmall, fun s₀ hs₀ => ?_⟩
  calc
    (1 + (s₀ : ℝ)) * (3 * R ^ (-a)) ≤ (C * R ^ 2) * (3 * R ^ (-a)) :=
      mul_le_mul_of_nonneg_right hs₀ he'
    _ = (3 * C) * R ^ (2 - a) := by
      rw [sub_eq_add_neg, Real.rpow_add hRpos, Real.rpow_two]
      ring
    _ ≤ R ^ (a - 5 + ε) * R ^ (2 - a) :=
      mul_le_mul_of_nonneg_right hlarge (Real.rpow_nonneg hRpos.le _)
    _ = R ^ (-3 + ε) := by rw [← Real.rpow_add hRpos]; congr 1; ring

/-- The scalar premises of the guide-offset window for the start levels
of the powered experiment. The radius threshold is uniform in the launch
and in every plan with the prescribed rounded count. -/
theorem eventually_offset_rates (B : QG.Canonical.BH.System w f J F)
    (hb : QG.Canonical.BareSource.Calibration B b) (d : Mesh) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R : ℝ in atTop,
      Real.exp 2 ≤ R ∧ 1 < guideWidth d R * gap d R ∧
        let error := 3 * (width R / guideWidth d R) ^ 3
        0 ≤ error ∧ error < 1 ∧
          ∀ (i : Bool) (s₀ : ℕ), s₀ = startLevel d B i R →
            (1 + (s₀ : ℝ)) * error ≤ R ^ (-3 + ε) := by
  obtain ⟨C, _, hcount⟩ := eventually_startLevel_budget B hb d
  filter_upwards [eventually_offset_rates_of_budget d (C := C) hε, hcount]
    with R hrate hcount
  refine ⟨hrate.1, hrate.2.1, hrate.2.2.1, hrate.2.2.2.1, ?_⟩
  intro i s₀ hs₀
  exact hrate.2.2.2.2 s₀ (hs₀.symm ▸ hcount i)

end QG.Scalar.Records
