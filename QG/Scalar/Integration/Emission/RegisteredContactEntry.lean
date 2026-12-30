import QG.Scalar.BlackHoles.Microscopic.Residence.StationaryOpeningEntry
import QG.Scalar.Integration.Shapes.RegisteredShapeEntry

/-! The rounded entrance bounds before selecting any realized system. -/

open Filter Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open scoped Topology

namespace QG.Scalar.Integration.RegisteredEmission

set_option autoImplicit false

private theorem eventually_rawOpeningEntry (C a : ℝ) (ha : 0 < a) :
    ∀ᶠ j : ℕ in atTop, ∀ s : ScalarModel.BH.IdleLaw.Setting, s.1 = j →
      s.2.1 ∈ Icc (0.45 * r j) (2.1 * r j) →
      ∀ (d : Mesh s) (z : ℝ), z ∈ Ico 0 (s.2.1 / 4) → d.C ≤ C → a ≤ d.x₀ →
        let q := Driven.nearest ((s.2.1 - z - d.partner - reserve s) / spacing s)
        (0 < spacing s ∧ 0 ≤ s.2.1 - z - d.partner - reserve s) ∧
          main d q ∧ threshold s < mass s q ∧ threshold s < d.x₀ * s.2.1 := by
  have hr : Tendsto r atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hp (p : ℝ) (h : 0 < p) := (tendsto_rpow_atTop h).comp hr
  filter_upwards [hr.eventually_ge_atTop (3 * Real.exp 256),
    (hp (3/5) (by norm_num)).eventually_ge_atTop (48 * C),
    (hp (1/10) (by norm_num)).eventually_ge_atTop (max 6 (4 / a)), ShapeGrid.eventually_entry] with
    j hj hpartner hthreshold hUpper s hs hband d z hstopped hCd had q
  let M := s.2.1
  let p := M - z - d.partner - reserve s
  have hR : 0 < r j := by unfold r; positivity
  have hm : r j / 3 ≤ M := by linarith only [hband.1, hR]
  have hmass : Real.exp 256 ≤ M := by linarith only [hj, hm]
  have hM : 0 < M := (Real.exp_pos _).trans_le hmass
  have hlog : 256 ≤ Real.log M := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hmass
  have hlog₂ : (256 : ℝ)^2 ≤ length₂ s := pow_le_pow_left₀ (by norm_num) hlog 2
  have hs₀ : 0 < spacing s := div_pos (by positivity) (mul_pos hM (by linarith))
  obtain ⟨_, _, _, hx, _, _, _, _, _, hb⟩ := d.allowed
  have hpartner_le : d.partner ≤ M / 16 := by
    change 48 * C ≤ r j ^ (3/5:ℝ) at hpartner
    have htwo : 0 ≤ r j ^ (2/5:ℝ) := Real.rpow_nonneg hR.le _
    change d.partner ≤ d.C * r s.1 ^ (2/5:ℝ) at hb
    rw [hs] at hb
    have hb' := hb.trans (mul_le_mul_of_nonneg_right hCd htwo)
    have hprod := mul_le_mul_of_nonneg_right hpartner htwo
    rw [← Real.rpow_add hR, show (3/5:ℝ) + 2/5 = 1 by norm_num, Real.rpow_one] at hprod
    linarith only [hb', hprod, hm]
  have hreserve : reserve s ≤ M / 16 := by
    have hsqrt : (16 : ℝ) ≤ Real.sqrt (Real.log M) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 16)]
      exact Real.sqrt_le_sqrt (by norm_num; exact hlog)
    exact div_le_div_of_nonneg_left hM.le (by norm_num) hsqrt
  have hM₁ : 1 ≤ M := (Real.one_le_exp (by norm_num)).trans hmass
  have hspacing : spacing s / 2 ≤ M / 16 := by
    have hden : (256 : ℝ)^2 ≤ M * length₂ s :=
      hlog₂.trans (le_mul_of_one_le_left (by linarith) hM₁)
    have hle : spacing s ≤ (2 * Real.pi) / (256 : ℝ)^2 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hden
    linarith only [hle, hM₁, Real.pi_lt_four]
  have hp₀ : 0 ≤ p := by dsimp [p]; linarith only [hM, hstopped.2, hpartner_le, hreserve]
  have hround : |mass s q - p| ≤ spacing s / 2 := by
    change |mass s (Driven.nearest (p / spacing s)) - p| ≤ spacing s / 2
    have h := QG.Scalar.Records.nearest (p / spacing s) (div_nonneg hp₀ hs₀.le)
    have he : mass s (Driven.nearest (p / spacing s)) - p =
        ((Driven.nearest (p / spacing s) : ℝ) - p / spacing s) * spacing s := by
      rw [sub_mul, div_mul_cancel₀ _ hs₀.ne']
      rfl
    rw [he, abs_mul, abs_of_pos hs₀]
    linarith only [mul_le_mul_of_nonneg_right h hs₀.le]
  have hhalf : 9 * M / 16 ≤ mass s q := by
    have hh := (abs_le.mp hround).1
    dsimp [p] at hh
    linarith only [hh, hspacing, hstopped.2, hpartner_le, hreserve]
  have hupper : mass s q ≤ 2 * M := hUpper s hs hband d z hstopped.1
  have htprod : threshold s * r j ^ (1/10:ℝ) = r j := by
    unfold threshold
    rw [hs, ← Real.rpow_add hR]
    norm_num
  have htpos : 0 < threshold s := by
    unfold threshold
    rw [hs]
    positivity
  change max 6 (4 / a) ≤ r j ^ (1/10:ℝ) at hthreshold
  have ht : threshold s < mass s q := by
    have hh := mul_le_mul_of_nonneg_left ((le_max_left _ _).trans hthreshold) htpos.le
    rw [htprod] at hh
    linarith only [hh, hm, hhalf, hR]
  have ht' : threshold s < d.x₀ * M := by
    have hh := mul_le_mul_of_nonneg_left ((le_max_right _ _).trans hthreshold) htpos.le
    rw [htprod, mul_comm (threshold s), div_mul_eq_mul_div] at hh
    have hsmall := (div_le_iff₀ ha).mp hh
    have hh' := mul_le_mul_of_nonneg_right hm ha.le
    have hlast := mul_le_mul_of_nonneg_right had hM.le
    linarith only [hsmall, hh', hlast, htpos]
  refine ⟨⟨hs₀, hp₀⟩, ⟨?_, hupper⟩, ht, ht'⟩
  exact (mul_le_mul_of_nonneg_right hx.2.le hM.le).trans (by linarith only [hhalf, hM])

/-- The entry bounds hold on every late live key, with the floor chosen
from the mesh bounds before selecting the realized system. -/
theorem eventually_stationaryOpeningEntry (C a : ℝ) (ha : 0 < a) :
    ∀ᶠ j : ℕ in atTop, ∀ {c : Constants} {x : Realized c} {w : Field x} {f : Factors x} {J : ℝ} {F : Barrier}
        (B : QG.Canonical.BH.System w f J F), ∀ l : QG.Canonical.BH.IdleLaw.Live B, l.val.1 = j →
    ∀ d : Mesh l.val, d.C ≤ C → a ≤ d.x₀ →
      (0 < spacing l.val ∧ 0 ≤ l.val.2.1 - QG.Canonical.BH.IdleLaw.stopped B l.val -
        d.partner - reserve l.val) ∧
      main d (QG.Canonical.BH.IdleLaw.entry d B) ∧
      threshold l.val < mass l.val (QG.Canonical.BH.IdleLaw.entry d B) ∧
      threshold l.val < d.x₀ * l.val.2.1 := by
  filter_upwards [eventually_rawOpeningEntry C a ha] with j hj c x w f J F B l hl d hCd had
  have hband : l.val.2.1 ∈ Icc (0.45 * r j) (2.1 * r j) := by
    rw [← hl]
    exact l.property.2.1
  exact hj l.val hl hband d (QG.Canonical.BH.IdleLaw.stopped B l.val) l.property.2.2.2.1 hCd had

end QG.Scalar.Integration.RegisteredEmission
