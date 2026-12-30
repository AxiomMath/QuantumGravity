import QG.Scalar.Fields.Returns.Gap.RareReturnGapColourSum
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! A logarithmic prefix and subpower cost for the fixed gap schedule. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel
open private cutDyad cutDyad_pos gapStageWidth from QG.Scalar.Fields.Returns.Laws.RareScalarFilters
open private gapWidth_pos from QG.Scalar.Fields.Returns.Gap.RareReturnGapShell
open private incidentMeasure from QG.Scalar.Fields.Returns.Gap.RareReturnGapSpectator

private theorem gapThreshold_lower (T : ℕ → ℝ) (h₃ : 2 ≤ T 3)
    (hGrow : ∀ j ≥ 3, T j ^ 4 ≤ T (j+1)) (n : ℕ) : (2 : ℝ) ^ (n+1) ≤ T (n+3) := by
  induction n with
  | zero => simpa only [Nat.zero_add, pow_one] using h₃
  | succ n ih =>
    have hp : (2 : ℝ) ≤ 2 ^ (n+1) := by
      simpa only [pow_one] using
        (pow_le_pow_right₀ (by norm_num : 1 ≤ (2 : ℝ)) (show 1 ≤ n+1 by omega))
    have ht := hp.trans ih
    have ht' : 2 ≤ T (n+3)^3 := ht.trans (by
      simpa only [pow_one] using (pow_le_pow_right₀ (by linarith : 1 ≤ T (n+3)) (by decide : 1 ≤ 3)))
    calc
      _ = (2 : ℝ) ^ (n+1) * 2 := by rw [pow_succ]
      _ ≤ T (n+3) * 2 := mul_le_mul_of_nonneg_right ih (by norm_num)
      _ ≤ T (n+3) ^ 4 := by
        rw [show (4 : ℕ) = 1 + 3 by decide, pow_add, pow_one]
        exact mul_le_mul_of_nonneg_left ht' (by linarith)
      _ ≤ _ := hGrow (n+3) (by omega)

/-- The selected stage uses the original thresholds. Power-four separation alone gives the
upper logarithmic bound needed for the shell width estimate. -/
theorem rareReturn_gapStage_le_log (D : RareGapCut) (T : ℕ → ℝ)
    (h₃ : 2 ≤ T 3) (hGrow : ∀ j ≥ 3, T j ^ 4 ≤ T (j+1))
    (hStage : ∀ t, 3 < D.stage t → T (D.stage t) ≤ t) {t : ℝ} (ht : 1 ≤ t) :
    (D.stage t : ℝ) ≤ 3 + Real.log t / Real.log 2 := by
  have hlog₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  by_cases hj : 3 < D.stage t
  · let n := D.stage t - 3
    have hn : n + 3 = D.stage t := Nat.sub_add_cancel hj.le
    have hpow : (2 : ℝ) ^ (n+1) ≤ t := (gapThreshold_lower T h₃ hGrow n).trans (hn ▸ hStage t hj)
    have hlog := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow, Nat.cast_add, Nat.cast_one] at hlog
    have hn' : (D.stage t : ℝ) = (n : ℝ) + 3 := by exact_mod_cast hn.symm
    have hquot := (le_div_iff₀ hlog₂).mpr hlog
    linarith only [hn', hquot]
  · have hn : (D.stage t : ℝ) ≤ 3 := by exact_mod_cast (Nat.le_of_not_gt hj)
    exact hn.trans (le_add_of_nonneg_right (div_nonneg (Real.log_nonneg ht) hlog₂.le))

private theorem gapWidth_le_stage (D : RareGapCut) (t : ℝ) :
    gapStageWidth D t ≤ 2 + (D.stage t : ℝ) := by
  unfold gapStageWidth
  rcases Nat.eq_zero_or_pos (D.stage t) with h | h
  · simp [h]
  · have hs : (0 : ℝ) < D.stage t := Nat.cast_pos.mpr h
    have hl := Real.log_nonneg (show (1 : ℝ) ≤ D.stage t by exact_mod_cast h)
    have hh := Real.log_le_sub_one_of_pos (show 0 < 1 + Real.log (D.stage t : ℝ) by linarith)
    linarith [Real.log_le_sub_one_of_pos hs]

/-- A dyadic prefix extending to at least `L²`. -/
def rareReturn_gapLogPrefix (L : ℝ) : ℕ := ⌈2 * Real.log L / Real.log 2⌉₊

private def gapLogWidth (L : ℝ) : ℝ := 5 + 3 * Real.log L / Real.log 2

/-- The two prefix cardinalities and dyad widths entering the mixed rate. -/
def rareReturn_gapLogPrice (L : ℝ) : ℝ :=
  (rareReturn_gapLogPrefix L : ℝ)^2 * gapLogWidth L ^ 8

private theorem gapLogPrefix_upper {L : ℝ} (hL : 1 ≤ L) :
    (rareReturn_gapLogPrefix L : ℝ) ≤ 1 + 2 * Real.log L / Real.log 2 := by
  have hr : 0 ≤ 2 * Real.log L / Real.log 2 :=
    div_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg hL)) (Real.log_nonneg (by norm_num))
  simpa only [rareReturn_gapLogPrefix, add_comm] using (Nat.ceil_lt_add_one hr).le

private theorem gapLogPrefix_covers (D : RareGapCut) {L : ℝ} (hL : 0 < L) :
    L^2 ≤ cutDyad D.first (rareReturn_gapLogPrefix L) := by
  have hlog₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hceil := (div_le_iff₀ hlog₂).mp (Nat.le_ceil (2 * Real.log L / Real.log 2))
  change 2 * Real.log L ≤ (rareReturn_gapLogPrefix L : ℝ) * Real.log 2 at hceil
  apply (Real.log_le_log_iff (pow_pos hL _) (cutDyad_pos _ _)).mp
  rw [Real.log_pow, cutDyad, Real.log_pow, Nat.cast_add]
  norm_num at hceil ⊢
  nlinarith only [hceil, mul_nonneg (Nat.cast_nonneg D.first) hlog₂.le]

private theorem gapLogPrefix_dyad (D : RareGapCut) {L : ℝ} (hL : 0 < L)
    (hFirst : (2 : ℝ)^D.first ≤ L) {a : ℕ} (ha : a < rareReturn_gapLogPrefix L) :
    cutDyad D.first a ≤ L^3 := by
  have hlog₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ha' := (lt_div_iff₀ hlog₂).mp (Nat.lt_ceil.mp ha)
  have hd : (2 : ℝ)^a ≤ L^2 := by
    apply (Real.log_le_log_iff (by positivity) (pow_pos hL _)).mp
    rw [Real.log_pow, Real.log_pow]
    norm_num
    exact ha'.le
  rw [cutDyad, pow_add, show (3 : ℕ) = 2 + 1 by decide, pow_add, pow_one]
  exact mul_le_mul hd hFirst (by positivity) (by positivity)

private theorem gapLogWidth_prefix (D : RareGapCut) (T : ℕ → ℝ)
    (h₃ : 2 ≤ T 3) (hGrow : ∀ j ≥ 3, T j ^ 4 ≤ T (j+1))
    (hStage : ∀ t, 3 < D.stage t → T (D.stage t) ≤ t) {L : ℝ} (hL : 0 < L)
    (hFirst : (2 : ℝ)^D.first ≤ L) {a : ℕ} (ha : a < rareReturn_gapLogPrefix L) :
    gapStageWidth D (cutDyad D.first a) ≤ gapLogWidth L := by
  have ht : 1 ≤ cutDyad D.first a := one_le_pow₀ (by norm_num)
  have hlog := Real.log_le_log (cutDyad_pos _ _) (gapLogPrefix_dyad D hL hFirst ha)
  rw [Real.log_pow] at hlog
  have hh := div_le_div_of_nonneg_right hlog (Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num))
  norm_num at hh
  unfold gapLogWidth
  linarith only [gapWidth_le_stage D (cutDyad D.first a),
    rareReturn_gapStage_le_log D T h₃ hGrow hStage ht, hh]

private theorem affineLog_subpower {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    subpower atTop id (fun L : ℝ => A + B * Real.log L) 0 := by
  intro ε hε
  let d : ℝ := 1/(2*(B+1))
  have hd : 0 < d := by dsimp [d]; positivity
  have hB' : B*d ≤ 1/2 := by
    dsimp only [d]
    rw [mul_one_div, div_le_iff₀ (by positivity : 0 < 2*(B+1))]
    linarith
  filter_upwards [(isLittleO_log_rpow_atTop hε).def hd,
    (tendsto_rpow_atTop hε).eventually_ge_atTop (2*A), eventually_ge_atTop (1 : ℝ)] with L hlog hlarge hL
  have hp : 0 < L^ε := Real.rpow_pos_of_pos (by linarith) _
  simp only [Real.norm_eq_abs, abs_of_pos hp] at hlog
  rw [id, zero_add, abs_of_nonneg (by positivity [Real.log_nonneg hL])]
  have h1 : A ≤ (1/2 : ℝ) * L^ε := by linarith only [hlarge]
  have h2 : B * Real.log L ≤ (1/2 : ℝ) * L^ε := calc
    _ ≤ B * (d * L^ε) := mul_le_mul_of_nonneg_left ((le_abs_self _).trans hlog) hB
    _ = (B*d)*L^ε := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hB' hp.le
  linarith only [h1, h2]

private theorem gapLogWidth_subpower : subpower atTop id gapLogWidth 0 := by
  have h := affineLog_subpower (by norm_num : (0 : ℝ) ≤ 5) (show 0 ≤ 3 / Real.log 2 by positivity)
  convert h using 1
  funext L
  exact congrArg (fun x : ℝ => 5 + x) (mul_div_right_comm _ _ _)

private theorem gapLogPrefix_subpower : subpower atTop id (fun L : ℝ => (rareReturn_gapLogPrefix L : ℝ)) 0 := by
  intro ε hε
  have h := affineLog_subpower (by norm_num : (0 : ℝ) ≤ 1) (show 0 ≤ 2 / Real.log 2 by positivity) ε hε
  filter_upwards [h, eventually_ge_atTop (1 : ℝ)] with L hb hl
  simp only [id_eq, zero_add, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (rareReturn_gapLogPrefix L))]
  exact (gapLogPrefix_upper hl).trans (by simpa only [id_eq, zero_add, mul_div_right_comm] using (le_abs_self _).trans hb)

theorem rareReturn_gapLogPrice_subpower : subpower atTop id rareReturn_gapLogPrice 0 := by
  intro ε hε
  have hsmall : 0 < ε/10 := by positivity
  filter_upwards [gapLogWidth_subpower (ε/10) hsmall, gapLogPrefix_subpower (ε/10) hsmall,
    eventually_ge_atTop (1 : ℝ)] with L hw hn hL
  have hL₀ : 0 < L := by linarith
  have hW : 0 ≤ gapLogWidth L := by unfold gapLogWidth; positivity [Real.log_nonneg hL]
  simp only [id_eq, zero_add, abs_of_nonneg hW,
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (rareReturn_gapLogPrefix L))] at hw hn
  rw [id, zero_add, abs_of_nonneg (by unfold rareReturn_gapLogPrice; positivity)]
  calc
    _ ≤ (L^(ε/10))^2 * (L^(ε/10))^8 :=
      mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hn 2) (pow_le_pow_left₀ hW hw 8)
        (pow_nonneg hW _) (by positivity)
    _ = _ := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_natCast _ 8, ← Real.rpow_mul hL₀.le,
        ← Real.rpow_mul hL₀.le, ← Real.rpow_add hL₀]
      congr 1
      norm_num
      ring

/-- The stabilized ordered mixed contribution is `L⁻²` times a subpower
price on its physical annular input. The supplied thresholds are those
of the same `RareGapCut` used in the wave and in both colour sums. -/
theorem rareReturn_gapMixedColourSum_rate (c : Constants) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) [SigmaFinite ν]
      (cut : ShearCut) (D : RareGapCut) (T : ℕ → ℝ),
      2 ≤ T 3 → (∀ j ≥ 3, T j ^ 4 ≤ T (j+1)) → (∀ t, 3 < D.stage t → T (D.stage t) ≤ t) →
      ∀ {r R : ℝ}, 0 < r → 0 < R → ∀ᶠ L in atTop,
      ∀ (first second : ℕ) (i j l m : Axis) (f : Lp ℂ 2 (incidentMeasure ν)),
      (∀ᵐ x ∂incidentMeasure ν, f x ≠ 0 → r/L ≤ ‖x.1‖ ∧ ‖x.1‖ ≤ R/L) →
      let N := rareReturn_gapLogPrefix L
      ‖rareReturn_gapMixedColourSum ν c cut D first second N N i j l m f‖ ≤
        C * R^2 * rareReturn_gapLogPrice L / L^2 * ‖f‖ ∧
      ∀ M₁ M₂ : ℕ, N ≤ M₁ → N ≤ M₂ →
        rareReturn_gapMixedColourSum ν c cut D first second N N i j l m f =
          rareReturn_gapMixedColourSum ν c cut D first second M₁ M₂ i j l m f := by
  obtain ⟨C, hC, hBound⟩ := rareReturn_gapMixedColourSum_norm c
  refine ⟨C, hC, ?_⟩
  intro Y _ ν _ cut D T h₃ hGrow hStage r R hr hR
  have hh : 0 < (1/2 : ℝ) := by norm_num
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop ((2 : ℝ)^D.first),
    eventually_ge_atTop (1/r), (tendsto_rpow_atTop hh).eventually_ge_atTop (4/r),
    gapLogWidth_subpower (1/2) hh] with L hL hFirst hInv hFactor hWidth
  intro first second i j l m f hAnn N
  have hLp : 0 < L := by linarith
  have hW : 0 ≤ gapLogWidth L := by unfold gapLogWidth; positivity [Real.log_nonneg hL]
  have hprefix : ∀ a < N, gapStageWidth D (cutDyad D.first a) ≤ gapLogWidth L :=
    fun a ha => gapLogWidth_prefix D T h₃ hGrow hStage hLp hFirst ha
  have hbound := hBound ν cut D first second N N i j l m hLp hR hW
    (by simpa only [max_self] using hprefix) f (hAnn.mono fun _ h hx => (h hx).2)
  have he : (N : ℝ) * (N : ℝ) * C * R^2 * gapLogWidth L^8 / L^2 * ‖f‖ =
      C * R^2 * rareReturn_gapLogPrice L / L^2 * ‖f‖ := by
    unfold rareReturn_gapLogPrice
    change (N : ℝ) * (N : ℝ) * C * R^2 * gapLogWidth L^8 / L^2 * ‖f‖ =
      C * R^2 * ((N : ℝ)^2 * gapLogWidth L^8) / L^2 * ‖f‖
    ring
  refine ⟨hbound.trans_eq he, ?_⟩
  intro M₁ M₂ hM₁ hM₂
  have hcover : L^2 ≤ cutDyad D.first N := gapLogPrefix_covers D hLp
  have hFirstWindow : L/r ≤ L^2 := by
    rw [div_eq_mul_inv, pow_two]
    exact mul_le_mul_of_nonneg_left (by simpa only [one_div] using hInv) hLp.le
  have hSecondWidth : 4 * gapLogWidth L ≤ r*L := by
    simp only [id_eq, zero_add, abs_of_nonneg hW] at hWidth
    have hF := (div_le_iff₀ hr).mp hFactor
    have hh' : L^(1/2 : ℝ) * L^(1/2 : ℝ) = L := by rw [← Real.rpow_add hLp]; norm_num
    calc
      _ ≤ 4 * L^(1/2 : ℝ) := mul_le_mul_of_nonneg_left hWidth (by norm_num)
      _ ≤ (L^(1/2 : ℝ) * r) * L^(1/2 : ℝ) := mul_le_mul_of_nonneg_right hF (by positivity)
      _ = _ := by rw [mul_comm _ r, mul_assoc, hh']
  refine rareReturn_gapMixedColourSum_stable ν c cut D first second N N M₁ M₂ i j l m
    hLp hr hM₁ hM₂ (hFirstWindow.trans hcover) (fun a ha ht => ?_) f
    (hAnn.mono fun _ h hx => (h hx).1)
  apply le_trans _ hcover
  calc
    _ ≤ 4*(L/r)*gapLogWidth L := mul_le_mul (mul_le_mul_of_nonneg_left ht.le (by norm_num))
      (hprefix a ha) (gapWidth_pos _ _).le (by positivity)
    _ = (L/r) * (4 * gapLogWidth L) := by ring
    _ ≤ (L/r) * (r*L) := mul_le_mul_of_nonneg_left hSecondWidth (by positivity)
    _ = L^2 := by field_simp [hr.ne']

end QG.Scalar.Fields
