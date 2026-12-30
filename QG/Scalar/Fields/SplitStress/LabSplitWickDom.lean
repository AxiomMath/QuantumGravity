import QG.Scalar.Fields.SplitStress.LabSplitWickModePrice
import QG.Scalar.Fields.SplitStress.LabSplitWickPhase
import QG.Scalar.Fields.SplitStress.LabSplitMixedLimit
import QG.Boson.WeightedPair.Radial

/-! A product L² bound for the Wick modes with both open legs weighted. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Lab Boson Removal
open private dominatedL2_tendsto from QG.Scalar.Fields.SplitStress.LabSplitMixedLimit
open private removal_scalar_bound from QG.Boson.WeightedPair.Radial
open private measurable_shellMajorant from QG.Boson.DyadicBound

set_option autoImplicit false
set_option synthInstance.maxSize 4096

private theorem wick_log_bound {r : ℝ} (hr : 0 < r) (hCap : r ≤ 2) :
    Real.log (2 + 2 / r) ≤ 6 * r ^ (-1 / 2 : ℝ) := by
  have hRatio : 2 + 2 / r ≤ 6 / r := by
    rw [le_div_iff₀ hr, add_mul, div_mul_cancel₀ _ hr.ne']
    linarith
  calc
    _ ≤ (2 + 2 / r) ^ (1 / 2 : ℝ) / (1 / 2 : ℝ) :=
      Real.log_le_rpow_div (by positivity) (by norm_num)
    _ ≤ (6 / r) ^ (1 / 2 : ℝ) / (1 / 2 : ℝ) :=
      div_le_div_of_nonneg_right (Real.rpow_le_rpow (by positivity) hRatio (by norm_num)) (by norm_num)
    _ = (2 * Real.sqrt 6) * r ^ (-1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow, Real.sqrt_div (by norm_num),
        show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.rpow_neg hr.le, ← Real.sqrt_eq_rpow]
      ring
    _ ≤ _ := by
      have hSqrt : Real.sqrt 6 ≤ 3 := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
      exact mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hr.le _)

private theorem wick_removal_bound (k : Space3) (hk : 0 < ‖k‖) (hCap : ‖k‖ ≤ 2) :
    removalWeight k ≤ 6 / ‖k‖ := by
  have hSqrt : ‖k‖ ^ (1 / 2 : ℝ) ≤ 2 := by
    rw [← Real.sqrt_eq_rpow]
    exact (Real.sqrt_le_left (by norm_num)).mpr (hCap.trans (by norm_num))
  have hPower : ‖k‖ ^ (-1 / 2 : ℝ) * ‖k‖ = ‖k‖ ^ (1 / 2 : ℝ) := by
    calc
      _ = ‖k‖ ^ (-1 / 2 : ℝ) * ‖k‖ ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hk]; norm_num
  have hInv : ‖k‖ ^ (-1 / 2 : ℝ) ≤ 2 / ‖k‖ :=
    (le_div_iff₀ hk).mpr (hPower.le.trans hSqrt)
  exact (removal_scalar_bound hk hCap).trans
    ((mul_le_mul_of_nonneg_left hInv (by norm_num)).trans_eq (by ring))

/-- Every bounded profile has a common product majorant after weighting
by a function dominated by the two removal weights. -/
theorem labSplitWickMode_weighted_dom {c : Constants} {cut : ShearCut}
    {K : Shell 3 → Spins 3 → ℂ} {C : ℝ} (hC : 0 < C)
    (hlog : ∀ k s i, ‖K k s‖ * Real.sqrt ‖k 0‖ ≤ C * Real.log (2 + 2 / ‖k i‖))
    (hzero : ∀ k s, cut.weight k = 0 → K k s = 0) :
    ∃ D ≥ (0 : ℝ), ∀ (h : Mat3), h.PosDef →
      (∀ a b, |h a b - (1 : Mat3) a b| ≤ 3 / 16) →
      ∀ (j : Index) (s : Spins 3) (g : Space3 → ℂ),
        (∀ k, ‖g k‖ ≤ labSplitFourierNormalization) →
        ∀ (e b : Bool) (w : MomentumPair → ℝ),
          (∀ p, |w p| ≤ removalWeight p.1 * removalWeight p.2) →
          ∀ p, ‖(w p : ℂ) * labSplitWickMode c K h j s g e b p‖ ≤
            D * shellMajorant 0 p.1 * shellMajorant 0 p.2 := by
  obtain ⟨B, hB, hMode⟩ := labSplitWickMode_price (c := c) hC hlog hzero
  refine ⟨108 * B, by positivity, ?_⟩
  intro h hh hClose j s g hg e b w hw p
  let z := labSplitWickMode c K h j s g e b p
  change ‖(w p : ℂ) * z‖ ≤ _
  by_cases hz : z = 0
  · rw [hz, mul_zero, norm_zero]
    exact mul_nonneg (mul_nonneg (by positivity) (shellMajorant_nonneg _ _))
      (shellMajorant_nonneg _ _)
  obtain ⟨⟨hk, hkCap, _, hkLog⟩, ⟨hl, hlCap, _, _⟩⟩ :=
    hMode h hh hClose j s g hg e b p.1 p.2 hz
  have hW₁ : removalWeight p.1 ≤ 3 * ‖p.1‖ ^ (-1 / 2 : ℝ) :=
    removal_scalar_bound hk hkCap
  have hW₂ : removalWeight p.2 ≤ 6 / ‖p.2‖ := wick_removal_bound p.2 hl hlCap
  have hW : |w p| ≤ (3 * ‖p.1‖ ^ (-1 / 2 : ℝ)) * (6 / ‖p.2‖) :=
    (hw p).trans (mul_le_mul hW₁ hW₂ (removalWeight_nonneg _) (by positivity))
  have hLog : ‖z‖ ≤ B * (6 * ‖p.1‖ ^ (-1 / 2 : ℝ)) :=
    hkLog.trans (mul_le_mul_of_nonneg_left (wick_log_bound hk hkCap) hB)
  have hPow : ‖p.1‖ ^ (-1 / 2 : ℝ) * ‖p.1‖ ^ (-1 / 2 : ℝ) = ‖p.1‖⁻¹ := by
    rw [← Real.rpow_add hk, show (-1 / 2 : ℝ) + -1 / 2 = -1 by norm_num, Real.rpow_neg_one]
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  calc
    _ ≤ (3 * ‖p.1‖ ^ (-1 / 2 : ℝ)) * (6 / ‖p.2‖) *
        (B * (6 * ‖p.1‖ ^ (-1 / 2 : ℝ))) :=
      mul_le_mul hW hLog (norm_nonneg _) (by positivity)
    _ = (108 * B) * (‖p.1‖ ^ (-1 / 2 : ℝ) * ‖p.1‖ ^ (-1 / 2 : ℝ)) * (1 / ‖p.2‖) := by ring
    _ = _ := by
      simp only [hPow, shellMajorant, pow_zero, div_one, ite_eq_left hkCap, ite_eq_left hlCap, one_div]

/-- The weighted finite modes and the constant-profile mode belong to
product L², with one uniform norm bound and strong convergence. -/
theorem labSplitWickMode_weighted_tendsto {c : Constants} {cut : ShearCut}
    {K : Shell 3 → Spins 3 → ℂ} {C : ℝ} (hC : 0 < C)
    (hlog : ∀ k s i, ‖K k s‖ * Real.sqrt ‖k 0‖ ≤ C * Real.log (2 + 2 / ‖k i‖))
    (hzero : ∀ k s, cut.weight k = 0 → K k s = 0)
    (hK : ∀ s, Measurable fun k => K k s) :
    ∃ D ≥ (0 : ℝ), ∀ (R : Smoothing) (h : Mat3), h.PosDef →
      (∀ a b, |h a b - (1 : Mat3) a b| ≤ 3 / 16) →
      ∀ (j : Index) (s : Spins 3) (e b : Bool) {w : MomentumPair → ℝ},
        Measurable w → (∀ p, |w p| ≤ removalWeight p.1 * removalWeight p.2) →
        let U (n : ℕ) (p : MomentumPair) :=
          (w p : ℂ) * labSplitWickMode c K h j s (labSplitProbeProfile R n) e b p
        let V (p : MomentumPair) := (w p : ℂ) *
          labSplitWickMode c K h j s (fun _ => (labSplitFourierNormalization : ℂ)) e b p
        ∃ (hn : ∀ n, MemLp (U n) 2 volume) (hf : MemLp V 2 volume),
          Tendsto (fun n => (hn n).toLp _) atTop (𝓝 (hf.toLp _)) ∧
          (∀ n, ‖(hn n).toLp _‖ ≤ D) ∧ ‖hf.toLp _‖ ≤ D := by
  obtain ⟨A, hA, hDom⟩ := labSplitWickMode_weighted_dom (c := c) hC hlog hzero
  let P (p : MomentumPair) := shellMajorant 0 p.1 * shellMajorant 0 p.2
  have hLeg := (memLp_two_iff_integrable_sq (shellMajorant_mem 0).aestronglyMeasurable).mp
    (shellMajorant_mem 0)
  have hP₂ : Integrable (fun p => P p ^ 2) volume := by
    simpa only [P, mul_pow, Measure.volume_eq_prod] using hLeg.mul_prod hLeg
  have hPM : Measurable P :=
    ((measurable_shellMajorant 0).comp measurable_fst).mul
      ((measurable_shellMajorant 0).comp measurable_snd)
  let hP := (memLp_two_iff_integrable_sq hPM.aestronglyMeasurable).mpr hP₂
  let D := A * ‖hP.toLp P‖
  refine ⟨D, by unfold D; positivity, ?_⟩
  intro R h hh hClose j s e b w hw hwBound U V
  let G (p : MomentumPair) := A * P p
  have hG : MemLp G 2 volume := hP.const_mul A
  have hG₂ : Integrable (fun p => (2 * G p) ^ 2) volume := by
    have hm : MemLp (fun p => 2 * G p) 2 volume := hG.const_mul 2
    exact (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mp hm
  have hP₀ (p : MomentumPair) : 0 ≤ P p :=
    mul_nonneg (shellMajorant_nonneg 0 p.1) (shellMajorant_nonneg 0 p.2)
  have fit {F : MomentumPair → ℂ} (hF : Measurable F) (hFdom : ∀ p, ‖F p‖ ≤ G p) :
      ∃ h : MemLp F 2 volume, ‖h.toLp F‖ ≤ D := by
    let h := hG.mono hF.aestronglyMeasurable (ae_of_all _ fun p =>
      (hFdom p).trans_eq (Real.norm_of_nonneg (mul_nonneg hA (hP₀ p))).symm)
    refine ⟨h, ?_⟩
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [h.coeFn_toLp, hP.coeFn_toLp] with p hp hPp
    rw [hp, hPp, Real.norm_of_nonneg (hP₀ p)]
    exact hFdom p
  have hBound {g : Space3 → ℂ} (hg : ∀ k, ‖g k‖ ≤ labSplitFourierNormalization) :
      ∀ p, ‖(w p : ℂ) * labSplitWickMode c K h j s g e b p‖ ≤ G p := by
    intro p
    simpa only [G, P, mul_assoc] using hDom h hh hClose j s g hg e b w hwBound p
  have hMeas {g : Space3 → ℂ} (hg : Measurable g) :
      Measurable (fun p => (w p : ℂ) * labSplitWickMode c K h j s g e b p) :=
    hw.complex_ofReal.mul (labSplitWickMode_measurable c K h j s g e b (hK s) hg)
  have hU (n : ℕ) (p : MomentumPair) : ‖U n p‖ ≤ G p :=
    hBound (fun k => labSplitFourierProfile_norm_le R (((n + 1 : ℝ)⁻¹) • k)) p
  have hN : 0 ≤ labSplitFourierNormalization := by
    unfold labSplitFourierNormalization
    positivity
  have hV (p : MomentumPair) : ‖V p‖ ≤ G p :=
    hBound (fun _ => (Complex.norm_real _).trans_le ((Real.norm_of_nonneg hN).le)) p
  choose hn hNorm using fun n => fit (hMeas (labSplitProbeProfile_measurable R n)) (hU n)
  obtain ⟨hf, hNormf⟩ := fit (hMeas measurable_const) hV
  refine ⟨hn, hf, dominatedL2_tendsto hG₂ (fun n => ?_) ?_, hNorm, hNormf⟩
  · filter_upwards [(hn n).coeFn_toLp, hf.coeFn_toLp] with p hp hfp
    rw [hp, hfp, two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (hU n p) (hV p))
  · filter_upwards [ae_all_iff.2 (fun n => (hn n).coeFn_toLp), hf.coeFn_toLp] with p hp hfp
    rw [hfp]
    have hLimit : Tendsto (fun n => U n p) atTop (𝓝 (V p)) :=
      (labSplitWickMode_tendsto c K h j s R e b p).const_mul (w p : ℂ)
    exact hLimit.congr fun n => (hp n).symm

end QG.Scalar.Fields
