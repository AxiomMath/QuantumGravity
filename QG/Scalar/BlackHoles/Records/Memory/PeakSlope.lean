import QG.Scalar.BlackHoles.Records.Histories.ThermalAngularExhaustion
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith

/-! The entropy slope test at the fluctuation scale. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Records

private theorem clippedPoint_increment (x u : ℝ) :
    |min (x + u) 0 - min x 0 - (if x < 0 then u else 0)| ≤
      if |x| ≤ |u| then |u| else 0 := by
  by_cases hx : x < 0
  · rw [ite_eq_left hx, min_eq_left hx.le]
    by_cases h : x + u ≤ 0
    · rw [min_eq_left h]
      have he : x + u - x - u = 0 := by ring
      rw [he, abs_zero]
      split_ifs
      · exact abs_nonneg _
      · rfl
    · have hp : 0 < x + u := lt_of_not_ge h
      have hu : 0 < u := by linarith
      have hxu : |x| ≤ |u| := by
        rw [abs_of_neg hx, abs_of_pos hu]
        linarith
      rw [min_eq_right hp.le, ite_eq_left hxu, abs_of_neg (by linarith), abs_of_pos hu]
      linarith
  · have hx' : 0 ≤ x := le_of_not_gt hx
    rw [ite_eq_right hx, min_eq_right hx', sub_zero, sub_zero]
    by_cases h : x + u ≤ 0
    · have hu : u ≤ 0 := by linarith
      have hxu : |x| ≤ |u| := by
        rw [abs_of_nonneg hx', abs_of_nonpos hu]
        linarith
      rw [min_eq_left h, ite_eq_left hxu, abs_of_nonpos h, abs_of_nonpos hu]
      linarith
    · rw [min_eq_right (le_of_not_ge h), abs_zero]
      split_ifs
      · exact abs_nonneg _
      · rfl

/-- A local linear mass bound at the tie gives a quadratic error for the
first difference of the clipped mean. The law can include any old-record
surprisal shift. -/
theorem clippedMean_increment_error {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → ℝ)
    (hX : Measurable X) (hXi : Integrable X μ) {K u : ℝ}
    (hdensity : μ.real {ω | |X ω| ≤ |u|} ≤ K * |u|) :
    |(∫ ω, min (X ω + u) 0 ∂μ) - (∫ ω, min (X ω) 0 ∂μ) -
      u * μ.real {ω | X ω < 0}| ≤ K * u ^ 2 := by
  let left : Set Ω := {ω | X ω < 0}
  let tie : Set Ω := {ω | |X ω| ≤ |u|}
  have hl : MeasurableSet left := measurableSet_lt hX measurable_const
  have habs : Measurable (fun ω => |X ω|) := by fun_prop
  have ht : MeasurableSet tie := measurableSet_le habs measurable_const
  have hmin (Y : Ω → ℝ) (hY : Measurable Y) (hYi : Integrable Y μ) :
      Integrable (fun ω => min (Y ω) 0) μ := by
    have hm : Measurable (fun ω => min (Y ω) 0) := by fun_prop
    apply hYi.abs.mono' hm.aestronglyMeasurable
    refine ae_of_all _ fun ω => ?_
    rw [Real.norm_eq_abs]
    by_cases hh : Y ω ≤ 0
    · rw [min_eq_left hh]
    · rw [min_eq_right (le_of_not_ge hh), abs_zero]
      exact abs_nonneg _
  have h₁ := hmin (fun ω => X ω + u) (by fun_prop) (hXi.add (integrable_const u))
  have h₂ := hmin X hX hXi
  have h₃ : Integrable (left.indicator fun _ => u) μ := (integrable_const u).indicator hl
  have h₄ : Integrable (tie.indicator fun _ => |u|) μ := (integrable_const |u|).indicator ht
  have hi : ∫ ω, left.indicator (fun _ => u) ω ∂μ = u * μ.real left := by
    rw [integral_indicator_const u hl, smul_eq_mul, mul_comm]
  have hti : ∫ ω, tie.indicator (fun _ => |u|) ω ∂μ = |u| * μ.real tie := by
    rw [integral_indicator_const _ ht, smul_eq_mul, mul_comm]
  rw [← hi, ← integral_sub h₁ h₂]
  rw [show (∫ ω, min (X ω + u) 0 - min (X ω) 0 ∂μ) -
    (∫ ω, left.indicator (fun _ => u) ω ∂μ) =
    ∫ ω, min (X ω + u) 0 - min (X ω) 0 - left.indicator (fun _ => u) ω ∂μ
    from (integral_sub (h₁.sub h₂) h₃).symm]
  calc
    _ ≤ ∫ ω, |min (X ω + u) 0 - min (X ω) 0 - left.indicator (fun _ => u) ω| ∂μ := by
      simpa only [Real.norm_eq_abs] using
        norm_integral_le_integral_norm (μ := μ)
          (fun ω => min (X ω + u) 0 - min (X ω) 0 - left.indicator (fun _ => u) ω)
    _ ≤ ∫ ω, tie.indicator (fun _ => |u|) ω ∂μ := by
      apply integral_mono ((h₁.sub h₂).sub h₃).abs h₄
      intro ω
      simpa [left, tie, Set.indicator] using clippedPoint_increment (X ω) u
    _ ≤ _ := by
      rw [hti]
      have h := mul_le_mul_of_nonneg_left hdensity (abs_nonneg u)
      rwa [show |u| * (K * |u|) = K * u ^ 2 by
        calc
          _ = K * |u| ^ 2 := by ring
          _ = _ := by rw [sq_abs]] at h

/-- The two neighboring entropy tests at a cut bound its plus probability.
Here `a` is the capacity decrease and `b` the entropy production. The
error includes the cost of comparing the actual entropy to a locally
frozen clipped score. -/
theorem nearPeak_probability_error {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → ℝ)
    (hX : Measurable X) (hXi : Integrable X μ)
    {a b u K loss : ℝ} (hu : 0 < u) (hab : 0 < a + b)
    (hdensity : μ.real {ω | |X ω| ≤ (a + b) * u} ≤ K * ((a + b) * u))
    (hplus : -a * u + (∫ ω, min (X ω + (a + b) * u) 0 ∂μ) -
      (∫ ω, min (X ω) 0 ∂μ) ≤ loss)
    (hminus : a * u + (∫ ω, min (X ω + (a + b) * (-u)) 0 ∂μ) -
      (∫ ω, min (X ω) 0 ∂μ) ≤ loss) :
    |(1 - μ.real {ω | X ω < 0}) - b / (a + b)| ≤
      (loss / u + K * (a + b) ^ 2 * u) / (a + b) := by
  let q := μ.real {ω | X ω < 0}
  have hs : 0 < (a + b) * u := mul_pos hab hu
  have hp := clippedMean_increment_error μ X hX hXi
    (u := (a + b) * u) (by simpa [abs_of_pos hs] using hdensity)
  have hn := clippedMean_increment_error μ X hX hXi
    (u := (a + b) * (-u)) (by simpa [abs_mul, abs_of_pos hab, abs_of_pos hu] using hdensity)
  have h1 : u * (b - (a + b) * (1 - q)) ≤ loss + K * ((a + b) * u) ^ 2 := by
    dsimp [q]
    nlinarith only [hplus, (abs_le.mp hp).1]
  have h2 : -(u * (b - (a + b) * (1 - q))) ≤ loss + K * ((a + b) * u) ^ 2 := by
    dsimp [q]
    nlinarith only [hminus, (abs_le.mp hn).1]
  have hd : (a + b) * u * |(1 - q) - b / (a + b)| ≤
      loss + K * ((a + b) * u) ^ 2 := by
    conv_lhs => arg 1; rw [← abs_of_pos hs]
    rw [← abs_mul, show (a + b) * u * (1 - q - b / (a + b)) =
      -(u * (b - (a + b) * (1 - q))) by field_simp; ring]
    exact abs_le.mpr ⟨by linarith only [h1], h2⟩
  have he : (a + b) * u * ((loss / u + K * (a + b) ^ 2 * u) / (a + b)) =
      loss + K * ((a + b) * u) ^ 2 := by
    field_simp
  exact le_of_mul_le_mul_left (hd.trans_eq he.symm) hs

open ScalarModel ScalarModel.Null ScalarModel.BH ScalarModel.BH.Driven
open QG.Scalar.Barriers (alpha_pos sigmaRate_pos)

/-- The slope-selected recovery probability converges to the canonical
fraction on compact positive masses. In particular, the degree threshold
and mesh tolerance follow the prescribed frozen order. -/
theorem thermalPeak_fraction_frozen (F : Barrier) {x₀ x₁ ε : ℝ}
    (hx₀ : 0 < x₀) (hx₁ : x₀ ≤ x₁) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ lines : Finset ModeIndex, degreeLines N ⊆ lines →
      ∃ η > (0 : ℝ), ∀ d : Mesh, d.list = lines →
        d.δ < η → |d.rate - 4 * Real.pi| < η → |d.v - 1| < η →
        ∀ x ∈ Icc x₀ x₁,
          |production d F x / (2 * d.rate * x * drift d F x + production d F x) -
            ScalarModel.BH.Page.fraction F| < ε := by
  let α := alpha F
  let σ := sigmaRate F
  let G := 8 * Real.pi * α + σ
  let C := 2 * (4 * Real.pi + 1) * x₁ ^ 2 + 2 * α + x₁ + 1
  let T := G * min 1 ε / 16
  let E := T / C
  have hα : 0 < α := alpha_pos F
  have hσ : 0 < σ := sigmaRate_pos F
  have hG : 0 < G := by dsimp [G]; positivity
  have hC : 0 < C := by have := hx₀.trans_le hx₁; dsimp [C]; positivity
  have hT : 0 < T := by dsimp [T]; exact div_pos (mul_pos hG (lt_min zero_lt_one hε)) (by norm_num)
  have hE : 0 < E := div_pos hT hC
  obtain ⟨N, hN⟩ := thermalRates_frozen_approximation F (x₁ := x₁) hx₀ hE
  refine ⟨N, fun lines hl => ?_⟩
  obtain ⟨η, hη, hrates⟩ := hN lines hl
  refine ⟨min η (min 1 E), lt_min hη (lt_min zero_lt_one hE), ?_⟩
  intro d hlist hδ hr hv x hx
  have hη' : min η (min 1 E) ≤ η := min_le_left _ _
  have hη₁ : min η (min 1 E) ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hηE : min η (min 1 E) ≤ E := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨hf, hg⟩ := hrates d hlist (hδ.trans_le hη') (hr.trans_le hη') (hv.trans_le hη') x hx
  let A := 2 * d.rate * x ^ 2 * drift d F x
  let B := x * production d F x
  have hxpos := hx₀.trans_le hx.1
  have hrate : 0 < d.rate := d.positive.2.2.2.2.2.1
  have hrbound : d.rate ≤ 4 * Real.pi + 1 := by
    linarith only [le_abs_self (d.rate - 4 * Real.pi), hr.trans_le hη₁]
  have hAl : |A - 8 * Real.pi * α| ≤
      (2 * (4 * Real.pi + 1) * x₁ ^ 2 + 2 * α) * E := by
    have htrans : A - 8 * Real.pi * α =
        2 * d.rate * x ^ 2 * (drift d F x - α / x ^ 2) +
          2 * α * (d.rate - 4 * Real.pi) := by
      dsimp [A]
      field_simp
      ring
    rw [htrans]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul (2 * α), abs_of_nonneg (by positivity : 0 ≤ 2 * d.rate * x ^ 2),
      abs_of_pos (by positivity : 0 < 2 * α)]
    have hc : 2 * d.rate * x ^ 2 ≤ 2 * (4 * Real.pi + 1) * x₁ ^ 2 :=
      mul_le_mul (mul_le_mul_of_nonneg_left hrbound (by norm_num))
        (pow_le_pow_left₀ hxpos.le hx.2 2) (sq_nonneg x) (by positivity)
    have h₁ := mul_le_mul hc hf.le (abs_nonneg _) (by positivity : 0 ≤ 2 * (4 * Real.pi + 1) * x₁ ^ 2)
    have h₂ := mul_le_mul_of_nonneg_left (hr.trans_le hηE).le (by positivity : 0 ≤ 2 * α)
    linarith only [show |drift d F x - α / x ^ 2| ≤ E from hf.le, h₁, h₂]
  have hBl : |B - σ| ≤ x₁ * E := by
    have he : B - σ = x * (production d F x - σ / x) := by dsimp [B]; field_simp
    rw [he, abs_mul, abs_of_pos hxpos]
    exact mul_le_mul hx.2 hg.le (abs_nonneg _) (hxpos.le.trans hx.2)
  have htot : |A + B - G| ≤ T := by
    dsimp only [G]
    rw [show A + B - (8 * Real.pi * α + σ) =
      (A - 8 * Real.pi * α) + (B - σ) by ring]
    refine (abs_add_le _ _).trans ((add_le_add hAl hBl).trans ?_)
    have he : C * E = T := mul_div_cancel₀ _ hC.ne'
    dsimp only [C] at he
    linarith only [he, hE]
  have hBt : |B - σ| ≤ T := by
    refine hBl.trans ?_
    rw [← mul_div_cancel₀ T hC.ne']
    change x₁ * E ≤ C * E
    apply mul_le_mul_of_nonneg_right _ hE.le
    dsimp only [C]
    linarith only [show 0 ≤ 2 * (4 * Real.pi + 1) * x₁ ^ 2 by positivity, hα]
  have hT₀ : T ≤ G / 16 := by
    dsimp [T]
    linarith only [mul_le_mul_of_nonneg_left (min_le_left 1 ε) hG.le]
  have hd : G / 2 ≤ A + B := by linarith only [(abs_le.mp htot).1, hT₀, hG]
  have hp : 0 < A + B := (half_pos hG).trans_le hd
  have hσG : σ ≤ G := by dsimp [G]; linarith only [show 0 ≤ 8 * Real.pi * α by positivity]
  have hquot : |B / (A + B) - σ / G| ≤ 4 * T / G := by
    have he : B / (A + B) - σ / G =
        ((B - σ) - (σ / G) * (A + B - G)) / (A + B) := by
      field_simp
      ring
    rw [he, abs_div, abs_of_pos hp]
    apply (div_le_iff₀ hp).mpr
    have habs : |(B - σ) - σ / G * (A + B - G)| ≤ 2 * T := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ σ / G)]
      have hv : (σ / G) * |A + B - G| ≤ T :=
        (mul_le_of_le_one_left (abs_nonneg _) ((div_le_one hG).mpr hσG)).trans htot
      linarith
    refine habs.trans ?_
    have hf : (4 * T / G) * (G / 2) = 2 * T := by field_simp; ring
    rw [← hf]
    exact mul_le_mul_of_nonneg_left hd (by positivity)
  have hlast : 4 * T / G < ε := by
    have he : 4 * T / G = min 1 ε / 4 := by dsimp [T]; field_simp; ring
    rw [he]
    linarith only [min_le_right 1 ε, hε]
  have hAB : A + B = x * (2 * d.rate * x * drift d F x + production d F x) := by
    dsimp [A, B]
    ring
  have hdiff : B / (A + B) = production d F x / (2 * d.rate * x * drift d F x + production d F x) := by
    rw [hAB]
    dsimp [B]
    exact mul_div_mul_left _ _ hxpos.ne'
  rw [hdiff, show σ / G = ScalarModel.BH.Page.fraction F by simp [G, α, σ, ScalarModel.BH.Page.fraction, add_comm]] at hquot
  exact hquot.trans_lt hlast

end QG.Scalar.Records
