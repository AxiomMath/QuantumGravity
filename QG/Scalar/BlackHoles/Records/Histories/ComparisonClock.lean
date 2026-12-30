import QG.Scalar.BlackHoles.Records.Histories.AverageError
import QG.Scalar.BlackHoles.Records.Histories.CenteredOccupation
import QG.Scalar.BlackHoles.Records.Histories.ComparisonShift
import QG.Scalar.BlackHoles.Records.Histories.OffsetRates
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import QG.Scalar.BlackHoles.Records.Memory.Prefixes

/-! Clock averaging for the actual normalized histories, with a quadratic
rather than linear offset error. -/

noncomputable section
open Filter
open scoped Classical InnerProductSpace
namespace QG.Scalar.Records
open ScalarModel ScalarModel.BH ScalarModel.BH.Driven ScalarModel.RecordTape Witness Recognition
open Canonical.BH.Driven (GuideComparison Load)
open Canonical.GuideOffset

variable {F : Barrier} {d : Mesh} {R : ℝ} {s₀ : ℕ}
variable {t : Schedule F d R s₀} {L : Route t} {P : Tape}
variable {c : Constants} {x : Realized c} {w : ScalarModel.Field x} {J : ℝ}
variable {f : Factors x} {B : Canonical.BH.System w f J F}
variable {i : Bool} {A : Canonical.BH.Occupation B} {h : R ≥ A.first} {ε δ : ℝ}
variable {a : Load A i h d s₀ ε δ} {D₀ : Receiver t L P} {z : Draw t}

/-- Even the zero-mass ending observes the same total quantum ceiling. -/
theorem path_count_le (π : Path t) (hπ : Driven.probability t π ≠ 0) :
    (∑ u : t.Port, (π u).val) ≤ s₀ := by
  have hspend := path_spend_le t π hπ (t.slots * t.rounds) le_rfl
  simp only [Fin.isLt, ite_true] at hspend
  refine (Finset.sum_le_sum fun u _ => ?_).trans hspend
  have hfreq : 1 ≤ t.freq u := (t.whole.mapsTo (Set.mem_univ (t.index u))).2.1
  simpa only [mul_one] using Nat.mul_le_mul_left (π u).val hfreq

/-- The first difference is governed by the rms detuning and the load width,
and the symmetric second difference by the second detuning moment and the
square root of the fourth centered load moment. -/
theorem comparison_centered_transfer (I : GuideComparison a D₀ z) (W : Window D₀ ε)
    (hgap : 1 < guideWidth d R * gap d R)
    {K : ℝ} (hK : 0 ≤ K) (v : Letters.E) (hv : ‖v‖ = 1)
    (hcell : comparisonCellFourth a v ≤ K ^ 2)
    {ρ : ℝ} (hρ : ρ ∈ Set.Icc (-width R) (width R)) :
    let g := 2 * Real.sqrt s₀ / guideWidth d R
    let j := 13 * (s₀ : ℝ) / (guideWidth d R) ^ 2
    ‖I.transfer ρ v - I.transfer 0 v‖ ≤ (R ^ ε + g) * |ρ| ∧
      ‖I.transfer ρ v + I.transfer (-ρ) v - (2 : ℂ) • I.transfer 0 v‖ ≤
        (K + 2 * g * R ^ ε + j) * ρ ^ 2 := by
  let g := 2 * Real.sqrt s₀ / guideWidth d R
  let j := 13 * (s₀ : ℝ) / (guideWidth d R) ^ 2
  have hR : 0 < R := (zero_lt_one.trans A.floor).trans_le h
  have hw : 0 < guideWidth d R := Real.rpow_pos_of_pos hR _
  apply comparison_transfer_shift I W (g := g) (j := j) (by positivity) (by positivity)
    hK _ _ hρ v hv hcell
  · intro σ hσ π hπ u
    have hc : (↑(∑ k : t.Port, (π k).val) : ℝ) ≤ s₀ := by exact_mod_cast path_count_le π hπ
    refine ((offsetGuide_centered_shift_bounds D₀ I.oldInput W hR hgap hσ π u).1).trans ?_
    calc
      _ ≤ 2 * Real.sqrt s₀ * (|σ| / guideWidth d R) * ‖u‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hc) (by norm_num))
          (div_nonneg (abs_nonneg _) hw.le)) (norm_nonneg _)
      _ = _ := by dsimp only [g]; ring
  · intro σ hσ π hπ u
    have hc : (↑(∑ k : t.Port, (π k).val) : ℝ) ≤ s₀ := by exact_mod_cast path_count_le π hπ
    have he := (offsetGuide_centered_shift_bounds D₀ I.oldInput W hR hgap hσ π u).2.2
    rw [← Nat.cast_smul_eq_nsmul ℂ, Nat.cast_ofNat] at he
    refine he.trans ?_
    calc
      _ ≤ 13 * (s₀ : ℝ) * (σ / guideWidth d R) ^ 2 * ‖u‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hc (by norm_num)) (sq_nonneg _)) (norm_nonneg _)
      _ = _ := by dsimp only [j]; ring

/-- Integrating the actual finite guide comparison, uniformly in the draw.
The fourth moment is the only input estimate beyond the canonical load widths. -/
theorem guideComparison_clock_error (I : GuideComparison a D₀ z) (W : Window D₀ ε)
    (hgap : 1 < guideWidth d R * gap d R) (ξ : Dial R) {K : ℝ} (hK : 0 ≤ K)
    (hcell : ∀ v : Letters.E, ‖v‖ = 1 → comparisonCellFourth a v ≤ K ^ 2) :
    let g := 2 * Real.sqrt s₀ / guideWidth d R
    let j := 13 * (s₀ : ℝ) / (guideWidth d R) ^ 2
    ∃ C : Channel Letters P.H,
      Canonical.BH.Driven.offsetAverage I ξ C.pull ∧
      ErrorLE C.pull (I.read 0)
        (9 * (K + 2 * g * R ^ ε + j + (R ^ ε + g) ^ 2) * (width R) ^ 2) := by
  let I₀ := comparison a D₀ I.oldInput W z
  have hR : 0 < R := (zero_lt_one.trans A.floor).trans_le h
  obtain ⟨C, hC⟩ := guideComparison_offsetAverage a D₀ W I₀ ξ
  have hC' : Canonical.BH.Driven.offsetAverage I ξ C.pull := by
    obtain ⟨D, hD⟩ := guideComparison_offsetAverage a D₀ W I ξ
    have hEq : C = D := channel_eq_of_pull_eq fun T => by
      apply ContinuousLinearMap.ext
      intro v
      apply ext_inner_left ℂ
      intro u
      rw [offsetAverage_dialEntry a D₀ I₀ ξ hC, offsetAverage_dialEntry a D₀ I ξ hD]
      apply MeasureTheory.integral_congr_ae
      filter_upwards [dialMeasure_ae_window ξ hR] with ρ hρ
      exact congrArg (fun T : Op Letters => ⟪u,T v⟫_ℂ) (comparison_read_eq I W hρ T).symm
    exact hEq ▸ hD
  refine ⟨C, hC', C, process I₀.divide.left (I₀.transfer 0), fun T => ⟨rfl, ?_⟩, ?_⟩
  · exact comparison_read_eq I W ⟨neg_nonpos.mpr (Real.rpow_nonneg hR.le _),
      Real.rpow_nonneg hR.le _⟩ T
  · let transfer : ℝ → Iso Letters (Register (P.String × Residual d R s₀)) := I₀.transfer
    let trace : Channel (Register (P.String × Residual d R s₀)) P.H := I₀.divide.left
    have ha (T : Op P.H) (u v : Letters.E) :
        ⟪u, C.pull T v⟫_ℂ =
          ∫ ρ, ⟪transfer ρ u, trace.pull T (transfer ρ v)⟫_ℂ ∂dialMeasure ξ := by
      simp only [offsetAverage_dialEntry a D₀ I₀ ξ hC u v T]
      apply MeasureTheory.integral_congr_ae
      exact Filter.Eventually.of_forall fun ρ =>
        sandwichEntry (transfer ρ).toContinuousLinearMap (trace.pull T) u v
    have H := completeError_dial_average ξ hR transfer
      (comparison_transfer_measurable a D₀ I.oldInput W z) trace C ha
      (fun ρ hρ v hv => (comparison_centered_transfer I₀ W hgap hK v hv (hcell v hv) hρ).1)
      (fun ρ hρ v hv => (comparison_centered_transfer I₀ W hgap hK v hv (hcell v hv) hρ).2)
    simp only [Fintype.card_fin, Nat.cast_ofNat, show (3 : ℝ) ^ 2 = 9 by norm_num] at H
    exact H


/-- The clock error budget is uniform below a quadratic starting-level
ceiling. Any strictly smaller input slack is absorbed before taking the
radius threshold. -/
theorem eventually_comparison_clock_budget (d : Mesh) {C η ε' : ℝ}
    (hC : 0 ≤ C) (hη : 0 ≤ η) (hε' : 2 * η < ε') :
    ∀ᶠ R : ℝ in atTop, ∀ (s : ℕ) (K : ℝ), (s : ℝ) ≤ C * R ^ 2 → K ≤ R ^ η →
      let g := 2 * Real.sqrt s / guideWidth d R
      let j := 13 * (s : ℝ) / (guideWidth d R) ^ 2
      9 * (K + 2 * g * R ^ η + j + (R ^ η + g) ^ 2) * (width R) ^ 2 ≤
        R ^ (-15 / 8 + ε') / 2 := by
  let G := 2 * Real.sqrt C
  let H := 1 + 2 * G + 13 * C + (1 + G) ^ 2
  have hG : 0 ≤ G := by positivity
  have hH : 0 ≤ H := by positivity
  have hlarge := (tendsto_rpow_atTop (sub_pos.mpr hε')).eventually
    (eventually_ge_atTop (18 * H))
  filter_upwards [hlarge, eventually_ge_atTop (1 : ℝ)] with R hlarge hR s K hs hK
  have hR₀ : 0 < R := zero_lt_one.trans_le hR
  have hpower : 1 ≤ R ^ η := Real.one_le_rpow hR hη
  have hW : R ≤ guideWidth d R := by
    calc
      R = R ^ (1 : ℝ) := (Real.rpow_one R).symm
      _ ≤ _ := by
        unfold guideWidth
        have hz := d.positive.2.2.1.1
        exact Real.rpow_le_rpow_of_exponent_le hR (by linarith)
  have hW₀ : 0 < guideWidth d R := hR₀.trans_le hW
  let g := 2 * Real.sqrt s / guideWidth d R
  let j := 13 * (s : ℝ) / (guideWidth d R) ^ 2
  have hg : 0 ≤ g := by positivity
  have hg' : g ≤ G := by
    have hsq := Real.sqrt_le_sqrt hs
    rw [Real.sqrt_mul hC, Real.sqrt_sq hR₀.le] at hsq
    apply (div_le_iff₀ hW₀).mpr
    calc
      2 * Real.sqrt s ≤ G * R := by dsimp [G]; linarith
      _ ≤ G * guideWidth d R := mul_le_mul_of_nonneg_left hW hG
  have hj : j ≤ 13 * C := by
    apply (div_le_iff₀ (sq_pos_of_pos hW₀)).mpr
    have h₁ := mul_le_mul_of_nonneg_left hs (show (0 : ℝ) ≤ 13 by norm_num)
    have h₂ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR₀.le hW 2)
      (show 0 ≤ 13 * C by positivity)
    linarith
  have hq : 0 ≤ R ^ η + g := add_nonneg (by positivity) hg
  have hqr : R ^ η + g ≤ (1 + G) * R ^ η := by
    have h₁ := mul_le_mul_of_nonneg_left hpower hG
    rw [add_mul, one_mul]
    linarith
  have hηsq : R ^ η ≤ (R ^ η) ^ 2 := by nlinarith
  have hηsq' : 1 ≤ (R ^ η) ^ 2 := by linarith
  have hsum : K + 2 * g * R ^ η + j + (R ^ η + g) ^ 2 ≤ H * (R ^ η) ^ 2 := by
    have h₁ := hK.trans hηsq
    have h₂ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hg' (show (0 : ℝ) ≤ 2 by norm_num)) (by positivity : 0 ≤ R ^ η)
    have h₂' := mul_le_mul_of_nonneg_left hηsq (by positivity : 0 ≤ 2 * G)
    have h₃ := hj.trans (by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hηsq' (show 0 ≤ 13 * C by positivity))
    have h₄ := pow_le_pow_left₀ hq hqr 2
    rw [mul_pow] at h₄
    dsimp only [H]
    linarith
  have hclock : (R ^ η) ^ 2 * (width R) ^ 2 = R ^ (-15 / 8 + 2 * η) := by
    rw [width, ← Real.rpow_mul_natCast hR₀.le, ← Real.rpow_mul_natCast hR₀.le,
      ← Real.rpow_add hR₀]
    congr 1
    push_cast
    ring
  change 9 * (K + 2 * g * R ^ η + j + (R ^ η + g) ^ 2) * (width R) ^ 2 ≤ _
  calc
    _ ≤ 9 * (H * (R ^ η) ^ 2) * (width R) ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum (by norm_num)) (sq_nonneg _)
    _ = (9 * H) * R ^ (-15 / 8 + 2 * η) := by rw [← hclock]; ring
    _ ≤ R ^ (ε' - 2 * η) / 2 * R ^ (-15 / 8 + 2 * η) :=
      mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hR₀.le _)
    _ = _ := by
      rw [div_mul_eq_mul_div, ← Real.rpow_add hR₀]
      congr 2
      ring

end QG.Scalar.Records
