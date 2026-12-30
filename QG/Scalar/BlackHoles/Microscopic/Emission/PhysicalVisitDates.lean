import QG.Scalar.BlackHoles.Microscopic.Emission.PhysicalVisitFlight
import QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalTests
import QG.Scalar.BlackHoles.Barriers.Apertures.MeshEntropyCertificate
import QG.Scalar.BlackHoles.Barriers.Apertures.MeshPowerCertificate

/-! The canonical entropy peak lies in the interior of the opening-relative flight. -/

noncomputable section

open QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical.BH.IdleLaw (Opening)
open scoped Classical

namespace QG.Scalar.Microscopic.PhysicalCutCenter

open QG.Scalar.Barriers QG.Scalar.Records

open QG.Canonical.BH.Page (pageDate)
open QG.ScalarModel.BH.Page (fraction)

variable {F : Barrier} {c : Constants} {x : Realized c} {f : Factors x} {v : Field x}
  {J : ℝ} {B : QG.Canonical.BH.System v f J F} {s : IdleLaw.Setting}

/-- The checked power and entropy caps put the canonical peak strictly
after the opening limit for either input pulse. -/
theorem sourceEnd_lt_pageDate (a : QG.Canonical.BH.Pair J) (F : Barrier) (i : Bool) :
    QG.Canonical.BH.sourceEnd a i < pageDate a F i := by
  have hα := alpha_pos F
  have hσ := sigmaRate_pos F
  have hd : 0 < sigmaRate F + 8 * Real.pi * alpha F := by positivity
  have hfp : 0 < fraction F := div_pos hσ hd
  have hf : fraction F < 1 := (div_lt_one hd).mpr (lt_add_of_pos_right _ (by positivity))
  have hp : fraction F ^ (3 / 2 : ℝ) ≤ fraction F := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge hfp hf.le (by norm_num : (1 : ℝ) ≤ 3 / 2)
  have hα' : 0 < 1 / 600 - alpha F := by linarith only [alpha_mesh_lt F]
  have hden : sigmaRate F < 8 * Real.pi * (1 / 600 - alpha F) := by
    have h := mul_lt_mul_of_pos_right Real.pi_gt_three hα'
    nlinarith only [h, sigma_mesh_lt F, alpha_mesh_lt F]
  have ha : 600 * alpha F < 1 - fraction F := by
    unfold fraction
    rw [← div_self hd.ne', ← sub_div, lt_div_iff₀ hd]
    have hh := mul_lt_mul_of_pos_left hden hα
    nlinarith only [hh]
  have he : 0 < QG.Canonical.BH.extinction a F i := by
    have := mf_pos a i
    unfold QG.Canonical.BH.extinction
    positivity
  calc
    _ = QG.Canonical.BH.extinction a F i * (600 * alpha F) := by
      unfold QG.Canonical.BH.sourceEnd QG.Canonical.BH.extinction
      field_simp [hα.ne']
      ring
    _ < _ := mul_lt_mul_of_pos_left (ha.trans_le (sub_le_sub_left hp _)) he

/-- Volume V's time after the opening is positive and strictly less
than the remaining cubic flight time. -/
theorem pageElapsed_interior (a : QG.Canonical.BH.Pair J) (F : Barrier) (i : Bool) :
    0 < QG.Canonical.BH.atExhaustion a F i ∧
    0 < pageDate a F i - QG.Canonical.BH.sourceEnd a i ∧
    pageDate a F i - QG.Canonical.BH.sourceEnd a i < QG.Canonical.BH.atExhaustion a F i ^ 3 / (3 * alpha F) := by
  have hα := alpha_pos F
  have hs := sourceEnd_before_extinction a F i (by linarith only [alpha_mesh_lt F])
  have hp := (canonical_page_crossing a F i).1.2
  have hcube := mass_cube a F i hs
  have heq : QG.Canonical.BH.atExhaustion a F i ^ 3 / (3 * alpha F) =
      QG.Canonical.BH.extinction a F i - QG.Canonical.BH.sourceEnd a i := by
    change (QG.Canonical.BH.muLaw a F i (QG.Canonical.BH.sourceEnd a i)) ^ 3 / (3 * alpha F) = _
    rw [hcube, sub_div, ← QG.Canonical.BH.extinction, mul_div_cancel_left₀ _ (by positivity)]
  exact ⟨mass_pos a F i hs, sub_pos.mpr (sourceEnd_lt_pageDate a F i),
    heq ▸ sub_lt_sub_right hp _⟩

/-- One tolerance works uniformly for the score date, opening calendar
and finite clock rescaling. The elapsed window is chosen strictly inside
the limiting flight before selecting any retained key. -/
theorem exists_visitElapsed_window {page opening upper : ℝ}
    (hstart : opening < page) (hstop : page - opening < upper) :
    ∃ T > (0 : ℝ), ∃ δ > (0 : ℝ),
      ∀ {s : IdleLaw.Setting} {B : QG.Canonical.BH.System v f J F}
        (P : Opening B s) {R u y : ℝ}, 0 < R →
        |y - page| ≤ δ →
        |(u + opens s) / R ^ 3 - opening| ≤ δ →
        |visitTimeScale P / R ^ 3 - 1| ≤ δ →
        2 * T ≤ visitElapsed P R u y ∧ visitElapsed P R u y ≤ upper := by
  let T := (page - opening) / 4
  have hT : 0 < T := by dsimp only [T]; linarith only [hstart]
  have hupper : 0 < upper := (sub_pos.mpr hstart).trans hstop
  let δ := min (1 / 2) (min ((page - opening - 2 * T) / (2 + 2 * T))
    ((upper - (page - opening)) / (2 + upper)))
  have hd : 0 < δ := lt_min (by norm_num)
    (lt_min (div_pos (by dsimp only [T]; linarith only [hstart]) (by positivity))
      (div_pos (sub_pos.mpr hstop) (by positivity)))
  have hd₀ : δ ≤ 1 / 2 := min_le_left _ _
  have hd₁ : δ * (2 + 2 * T) ≤ page - opening - 2 * T :=
    (le_div_iff₀ (by positivity)).mp ((min_le_right _ _).trans (min_le_left _ _))
  have hd₂ : δ * (2 + upper) ≤ upper - (page - opening) :=
    (le_div_iff₀ (by positivity)).mp ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨T, hT, δ, hd, ?_⟩
  intro s B P R u y hR hy hopen hscale
  let a := (u + opens s) / R ^ 3
  let k := visitTimeScale P / R ^ 3
  have ha := abs_le.mp hopen
  have hy' := abs_le.mp hy
  have hk := abs_le.mp hscale
  have hk₀ : 0 < k := by change -(δ) ≤ k - 1 ∧ k - 1 ≤ δ at hk; linarith only [hk.1, hd₀]
  have hdiff₁ : 2 * T * k ≤ y - a := by
    have hh := mul_le_mul_of_nonneg_left (show k ≤ 1 + δ by linarith only [hk.2])
      (show 0 ≤ 2 * T by positivity)
    nlinarith only [hh, hd₁, hy'.1, ha.2]
  have hdiff₂ : y - a ≤ upper * k := by
    have hh := mul_le_mul_of_nonneg_left (show 1 - δ ≤ k by linarith only [hk.1]) hupper.le
    nlinarith only [hh, hd₂, hy'.2, ha.1]
  have hpos : 0 ≤ y - a := (mul_nonneg (by positivity) hk₀.le).trans hdiff₁
  have he : (y - a) * R ^ 3 = R ^ 3 * y - u - opens s := by
    dsimp only [a]
    field_simp [hR.ne']
    ring
  have hraw : 0 ≤ R ^ 3 * y - u - opens s := he ▸ mul_nonneg hpos (by positivity)
  have htime : visitElapsed P R u y = (y - a) / k := by
    unfold visitElapsed
    rw [max_eq_left hraw, ← he]
    dsimp only [k]
    rw [div_div_eq_mul_div]
  rw [htime]
  exact ⟨(le_div_iff₀ hk₀).mpr hdiff₁, (div_le_iff₀ hk₀).mpr hdiff₂⟩

end QG.Scalar.Microscopic.PhysicalCutCenter
