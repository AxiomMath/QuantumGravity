import QG.Scalar.Fields.SplitStress.LabSplitMixedLimit
import QG.Boson.WeightedPair.Radial

/-! Time-averaged decay and strong convergence for a single open leg. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Lab Boson
open private dominatedL2_tendsto from QG.Scalar.Fields.SplitStress.LabSplitMixedLimit
open private removal_scalar_bound from QG.Boson.WeightedPair.Radial

set_option autoImplicit false
set_option synthInstance.maxSize 4096

private theorem single_time_dom (R : Smoothing) {ρ A σ : ℝ}
    (hρ : 0 < ρ) (hA : 0 ≤ A) (hσ : σ = 1 ∨ σ = -1)
    (k : Space3) {w : ℝ} (hw : |w| ≤ (1 + ‖k‖) * removalWeight k)
    {z : ℂ} (hz : ‖z‖ ≤ A * ‖k‖^(5/2 : ℝ)) (hs : 2 < ‖k‖ → z = 0) :
    ‖(w : ℂ) * labSplitTimeFactor R ρ (σ * ‖k‖) * z‖ ≤
      (9 * labSplitTimeDecayConstant R) * A * ρ^(-3 : ℤ) * shellMajorant 0 k := by
  have hC := labSplitTimeDecayConstant_nonneg R
  have hNonneg : 0 ≤
      (9 * labSplitTimeDecayConstant R) * A * ρ^(-3 : ℤ) * shellMajorant 0 k :=
    mul_nonneg (by positivity) (shellMajorant_nonneg 0 k)
  by_cases hCut : ‖k‖ ≤ 2
  · by_cases hk : ‖k‖ = 0
    · have hz₀ : z = 0 := norm_le_zero_iff.mp (by
        simpa only [hk, Real.zero_rpow (show (5/2 : ℝ) ≠ 0 by norm_num), mul_zero] using hz)
      simpa only [hz₀, mul_zero, norm_zero] using hNonneg
    · let r := ‖k‖
      have hr : 0 < r := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hk)
      have hσ₁ : ‖σ‖ = 1 := by rcases hσ with rfl | rfl <;> simp
      have hω : ‖σ * ‖k‖‖ = r := by
        rw [norm_mul, hσ₁, one_mul, Real.norm_of_nonneg (norm_nonneg k)]
      have hDen : (ρ * r)^3 ≤ (1 + ρ * r)^6 :=
        (pow_le_pow_left₀ (mul_nonneg hρ.le hr.le) (le_add_of_nonneg_left zero_le_one) 3).trans
          (pow_le_pow_right₀ (le_add_of_nonneg_right (mul_nonneg hρ.le hr.le))
            (by decide : 3 ≤ 6))
      have hTime : ‖labSplitTimeFactor R ρ (σ * ‖k‖)‖ ≤
          labSplitTimeDecayConstant R / (ρ * r)^3 := by
        have h := labSplitTimeFactor_decay R hρ (σ * ‖k‖)
        rw [hω] at h
        exact h.trans (div_le_div_of_nonneg_left hC (by positivity) hDen)
      have hWeight : |w| ≤ 9 * r^(-1/2 : ℝ) := by
        refine hw.trans ((mul_le_mul (by linarith : 1 + ‖k‖ ≤ 3)
          (removal_scalar_bound hr hCut) (removalWeight_nonneg k) (by norm_num)).trans_eq ?_)
        ring
      have hPower : r^(-1/2 : ℝ) * r^(5/2 : ℝ) = r^2 := by
        rw [← Real.rpow_add hr, show (-1/2 : ℝ) + 5/2 = 2 by norm_num, Real.rpow_two]
      have hShell : shellMajorant 0 k = 1 / r := by
        simp only [shellMajorant, pow_zero, div_one, ite_eq_left hCut, r]
      calc
        _ = |w| * ‖labSplitTimeFactor R ρ (σ * ‖k‖)‖ * ‖z‖ := by
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        _ ≤ (9 * r^(-1/2 : ℝ)) * (labSplitTimeDecayConstant R / (ρ * r)^3) *
            (A * r^(5/2 : ℝ)) :=
          mul_le_mul (mul_le_mul hWeight hTime (norm_nonneg _) (by positivity))
            hz (norm_nonneg _) (by positivity)
        _ = (9 * labSplitTimeDecayConstant R * A) *
            (r^(-1/2 : ℝ) * r^(5/2 : ℝ)) / (ρ * r)^3 := by ring
        _ = _ := by
          rw [hPower, hShell, mul_pow, zpow_neg]
          field_simp [hρ.ne', hr.ne']
  · simpa only [hs (lt_of_not_ge hCut), mul_zero, norm_zero] using hNonneg

/-- A single time-averaged open leg has order `ρ⁻³` in L², including at
the limit. The same bound holds for every measurable weight dominated
by the order-one removal weight. -/
theorem labSplitSingleDecay (R : Smoothing) :
    ∃ C ≥ (0 : ℝ), ∀ {ρ A σ : ℝ}, 0 < ρ → 0 ≤ A → (σ = 1 ∨ σ = -1) →
      ∀ {w : Space3 → ℝ}, Measurable w → (∀ k, |w k| ≤ (1 + ‖k‖) * removalWeight k) →
      ∀ {F : ℕ → Space3 → ℂ} {G : Space3 → ℂ},
        (∀ n, Measurable (F n)) →
        (∀ᵐ k ∂volume, Tendsto (fun n => F n k) atTop (𝓝 (G k))) →
        (∀ n, ∀ᵐ k ∂volume, ‖F n k‖ ≤ A * ‖k‖^(5/2 : ℝ) ∧ (2 < ‖k‖ → F n k = 0)) →
        let U (K : Space3 → ℂ) (k : Space3) :=
          (w k : ℂ) * labSplitTimeFactor R ρ (σ * ‖k‖) * K k
        ∃ (hF : ∀ n, MemLp (U (F n)) 2 volume) (hG : MemLp (U G) 2 volume),
          Tendsto (fun n => (hF n).toLp _) atTop (𝓝 (hG.toLp _)) ∧
          (∀ n, ‖(hF n).toLp _‖ ≤ C * A * ρ^(-3 : ℤ)) ∧
          ‖hG.toLp _‖ ≤ C * A * ρ^(-3 : ℤ) := by
  let S := (shellMajorant_mem 0).toLp (shellMajorant 0)
  let C := (9 * labSplitTimeDecayConstant R) * ‖S‖
  have hC₀ := labSplitTimeDecayConstant_nonneg R
  refine ⟨C, by dsimp only [C]; positivity, ?_⟩
  intro ρ A σ hρ hA hσ w hw hwBound F G hF hConv hBound U
  let B := (9 * labSplitTimeDecayConstant R) * A * ρ^(-3 : ℤ)
  let D (k : Space3) := B * shellMajorant 0 k
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hD : MemLp D 2 volume := (shellMajorant_mem 0).const_mul B
  have hD₀ (k : Space3) : 0 ≤ D k := mul_nonneg hB (shellMajorant_nonneg 0 k)
  let M (k : Space3) := (w k : ℂ) * labSplitTimeFactor R ρ (σ * ‖k‖)
  have hM : Measurable M := hw.complex_ofReal.mul
    ((labSplitTimeFactor_continuous R hρ).measurable.comp (measurable_const.mul measurable_norm))
  have hDom (n : ℕ) : ∀ᵐ k ∂volume, ‖U (F n) k‖ ≤ D k :=
    (hBound n).mono fun k hk => single_time_dom R hρ hA hσ k (hwBound k) hk.1 hk.2
  have hMeas (n : ℕ) : AEStronglyMeasurable (U (F n)) volume :=
    (hM.mul (hF n)).aestronglyMeasurable
  have hLimit : ∀ᵐ k ∂volume, Tendsto (fun n => U (F n) k) atTop (𝓝 (U G k)) :=
    hConv.mono fun k hk => hk.const_mul (M k)
  have hDomG : ∀ᵐ k ∂volume, ‖U G k‖ ≤ D k := by
    filter_upwards [hLimit, ae_all_iff.mpr hDom] with k hk hkn
    exact le_of_tendsto hk.norm (Eventually.of_forall hkn)
  have fit {V : Space3 → ℂ} (hV : AEStronglyMeasurable V volume)
      (hVD : ∀ᵐ k ∂volume, ‖V k‖ ≤ D k) :
      ∃ h : MemLp V 2 volume, ‖h.toLp _‖ ≤ C * A * ρ^(-3 : ℤ) := by
    let h := hD.mono hV (hVD.mono fun k hk => hk.trans_eq (Real.norm_of_nonneg (hD₀ k)).symm)
    refine ⟨h, ?_⟩
    calc
      _ ≤ B * ‖S‖ := by
        apply Lp.norm_le_mul_norm_of_ae_le_mul
        filter_upwards [h.coeFn_toLp, (shellMajorant_mem 0).coeFn_toLp, hVD] with k hV' hS hk
        change ‖h.toLp V k‖ ≤ B * ‖(shellMajorant_mem 0).toLp (shellMajorant 0) k‖
        rw [hV', hS, Real.norm_of_nonneg (shellMajorant_nonneg 0 k)]
        exact hk
      _ = _ := by dsimp only [B, C]; ring
  choose hn hNorm using fun n => fit (hMeas n) (hDom n)
  obtain ⟨hg, hNormG⟩ := fit (aestronglyMeasurable_of_tendsto_ae atTop hMeas hLimit) hDomG
  have hD₂ : Integrable (fun k => (2 * D k)^2) volume := by
    have hD' : MemLp (fun k => 2 * D k) 2 volume := hD.const_mul 2
    exact (memLp_two_iff_integrable_sq hD'.aestronglyMeasurable).mp hD'
  refine ⟨hn, hg, dominatedL2_tendsto hD₂ (fun n => ?_) ?_, hNorm, hNormG⟩
  · filter_upwards [(hn n).coeFn_toLp, hg.coeFn_toLp, hDom n, hDomG] with k hkn hkG hN hG
    rw [hkn, hkG, two_mul]
    exact (norm_sub_le _ _).trans (add_le_add hN hG)
  · filter_upwards [ae_all_iff.mpr (fun n => (hn n).coeFn_toLp), hg.coeFn_toLp, hLimit]
      with k hkn hkG hk
    rw [hkG]
    exact hk.congr fun n => (hkn n).symm

end QG.Scalar.Fields
