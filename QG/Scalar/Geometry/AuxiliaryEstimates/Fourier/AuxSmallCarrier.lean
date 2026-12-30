import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxPeriodicSolve
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-! Uniform scalar closure of the periodic Newton ball at quadratic size. -/

noncomputable section
open Filter MeasureTheory
open scoped ENNReal NNReal Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice
open QG.ScalarModel QG.Canonical QG.Geometry

private theorem mul_tendsto_finite {α : Type*} {f : Filter α} {u v : α → ℝ≥0∞}
    {a b : ℝ≥0∞} (hu : Tendsto u f (𝓝 a)) (hv : Tendsto v f (𝓝 b))
    (ha : a < ∞) (hb : b < ∞) :
    Tendsto (fun x => u x * v x) f (𝓝 (a*b)) :=
  ENNReal.Tendsto.mul hu (Or.inr hb.ne) hv (Or.inr ha.ne)

private theorem zero_mul_zero_tendsto {α : Type*} {f : Filter α} {u v : α → ℝ≥0∞}
    (hu : Tendsto u f (𝓝 0)) (hv : Tendsto v f (𝓝 0)) :
    Tendsto (fun x => u x * v x) f (𝓝 0) := by
  simpa only [zero_mul] using mul_tendsto_finite hu hv (by simp) (by simp)

private theorem const_mul_zero_tendsto {α : Type*} {f : Filter α} {u : α → ℝ≥0∞} {A : ℝ≥0∞}
    (hu : Tendsto u f (𝓝 0)) (hA : A < ∞) : Tendsto (fun x => A * u x) f (𝓝 0) := by
  simpa only [mul_zero] using ENNReal.Tendsto.const_mul hu (Or.inr hA.ne)

private theorem zero_add_zero_tendsto {α : Type*} {f : Filter α} {u v : α → ℝ≥0∞}
    (hu : Tendsto u f (𝓝 0)) (hv : Tendsto v f (𝓝 0)) :
    Tendsto (fun x => u x + v x) f (𝓝 0) := by
  simpa only [zero_add] using hu.add hv

private theorem periodicResidualSlope_eventually {α : Type*} {f : Filter α} (c : Constants) (s : ℕ)
    {K : ℝ≥0∞} (hK : K < ∞) {h w : α → ℝ≥0∞}
    (hh : Tendsto h f (𝓝 0)) (hw : Tendsto w f (𝓝 0)) :
    ∀ᶠ x in f, periodicResidualSlope c s K (h x) (w x) ≤ ((1 : ℝ≥0∞) / 2) := by
  let A := residualValueInverseConstant c * valueResidualConstant c s (K + 1)
  let B := residualFluxInverseConstant c * fluxResidualConstant s
  have hA : A < ∞ := ENNReal.mul_lt_top (residualValueInverseConstant_lt_top c)
    (valueResidualConstant_lt_top c s (ENNReal.add_lt_top.mpr ⟨hK, by simp⟩))
  have hB : B < ∞ := ENNReal.mul_lt_top (residualFluxInverseConstant_lt_top c) (fluxResidualConstant_lt_top s)
  have hKw := ENNReal.mul_lt_top hK affineValueConstant_lt_top
  have hKh := ENNReal.mul_lt_top hK affineRateConstant_lt_top
  have hLinear := const_mul_zero_tendsto hw affineRateConstant_lt_top
  have h₁ := zero_add_zero_tendsto (zero_add_zero_tendsto hLinear hLinear)
    (const_mul_zero_tendsto (zero_mul_zero_tendsto hw hw) hKw)
  have h₂ := zero_add_zero_tendsto (const_mul_zero_tendsto hh hKh) (const_mul_zero_tendsto hw hKw)
  have hsum := zero_add_zero_tendsto (const_mul_zero_tendsto h₁ hA) (const_mul_zero_tendsto h₂ hB)
  filter_upwards [hh.eventually_lt_const (show (0 : ℝ≥0∞) < 1 by simp),
    hsum.eventually_lt_const (show (0 : ℝ≥0∞) < 1 / 2 by norm_num)] with x hx hs
  refine (le_trans ?_ hs.le)
  unfold periodicResidualSlope
  have hc : valueResidualConstant c s (K * h x + 1) ≤ valueResidualConstant c s (K + 1) := by
    apply valueResidualConstant_mono
    exact add_le_add (by simpa only [mul_one] using mul_le_mul_right hx.le K) le_rfl
  refine (add_le_add (mul_le_mul_right (mul_le_mul_left hc _) _) le_rfl).trans_eq ?_
  unfold A B
  ring

/-- For small carrier data with weighted value and rate budgets at most (C\mu),
the Newton update is a half-contraction on a ball of radius (L\mu^2).
The constants are independent of the carrier frequency. -/
theorem periodicSmallCarrierConditions (c : Constants) (s : ℕ) {K : ℝ≥0∞} (hK : K < ∞)
    {r : ℝ≥0} (hr : 0 < r) (C : ℝ) (hC : 0 ≤ C) :
    ∃ L > 0, ∃ δ > 0, ∀ μ : ℝ, 0 ≤ μ → μ < δ →
      let ρ := L * μ^2
      let b := ENNReal.ofReal (C * μ)
      (‖(auxFourierNormalization : ℂ)‖ₑ * periodicValueBall b ρ ≤ (r : ℝ≥0∞)) ∧
      (2 * normalizedProductConstant s * ((Fintype.card ValueIndex : ℝ≥0∞) *
        periodicValueBall b ρ) ≤ (r : ℝ≥0∞)) ∧
      (periodicResidualSize c s K b b ≤ ENNReal.ofReal ((1 - (1 / 2 : ℝ)) * ρ)) ∧
      (periodicResidualSlope c s K (periodicValueBall b ρ) (periodicRateBall b ρ) ≤ (1 / 2 : ℝ≥0∞)) := by
  let M := residualValueInverseConstant c * valueResidualConstant c s (K * ENNReal.ofReal C) +
    residualFluxInverseConstant c * (fluxResidualConstant s * K)
  have hM : M < ∞ := ENNReal.add_lt_top.mpr
    ⟨ENNReal.mul_lt_top (residualValueInverseConstant_lt_top c)
      (valueResidualConstant_lt_top c s (ENNReal.mul_lt_top hK ENNReal.ofReal_lt_top)),
    ENNReal.mul_lt_top (residualFluxInverseConstant_lt_top c)
      (ENNReal.mul_lt_top (fluxResidualConstant_lt_top s) hK)⟩
  let L : ℝ := 2 * M.toReal * C^2 + 1
  have hL : 0 < L := by unfold L; positivity
  let b (μ : ℝ) := ENNReal.ofReal (C * μ)
  let ρ (μ : ℝ) := ENNReal.ofReal (L * μ^2)
  let h (μ : ℝ) := periodicValueBall (b μ) (L * μ^2)
  let w (μ : ℝ) := periodicRateBall (b μ) (L * μ^2)
  have hb : Tendsto b (𝓝 0) (𝓝 0) := by
    have hc : Continuous b := ENNReal.continuous_ofReal.comp (by fun_prop)
    simpa only [b, mul_zero, ENNReal.ofReal_zero] using hc.tendsto 0
  have hρ : Tendsto ρ (𝓝 0) (𝓝 0) := by
    have hc : Continuous ρ := ENNReal.continuous_ofReal.comp (by fun_prop)
    simpa only [ρ, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, ENNReal.ofReal_zero] using hc.tendsto 0
  have hh : Tendsto h (𝓝 0) (𝓝 0) :=
    zero_add_zero_tendsto hb (const_mul_zero_tendsto hρ affineValueConstant_lt_top)
  have hw : Tendsto w (𝓝 0) (𝓝 0) :=
    zero_add_zero_tendsto hb (const_mul_zero_tendsto hρ affineRateConstant_lt_top)
  have hEval := const_mul_zero_tendsto hh (show ‖(auxFourierNormalization : ℂ)‖ₑ < ∞ by simp)
  have hTaylor := const_mul_zero_tendsto
    (const_mul_zero_tendsto hh (show (Fintype.card ValueIndex : ℝ≥0∞) < ∞ by simp))
    (show 2 * normalizedProductConstant s < ∞ from
      ENNReal.mul_lt_top (by simp) (ENNReal.mul_lt_top (by simp) ENNReal.ofReal_lt_top))
  have hr' : (0 : ℝ≥0∞) < (r : ℝ≥0∞) := by exact_mod_cast hr
  have hSmall : ∀ᶠ μ : ℝ in 𝓝 0,
      μ < 1 ∧ ‖(auxFourierNormalization : ℂ)‖ₑ * h μ ≤ (r : ℝ≥0∞) ∧
      2 * normalizedProductConstant s * ((Fintype.card ValueIndex : ℝ≥0∞) * h μ) ≤ (r : ℝ≥0∞) ∧
      periodicResidualSlope c s K (h μ) (w μ) ≤ (1 / 2 : ℝ≥0∞) := by
    filter_upwards [Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num), hEval.eventually_lt_const hr',
      hTaylor.eventually_lt_const hr', periodicResidualSlope_eventually c s hK hh hw] with μ hμ he ht hs
    exact ⟨hμ, he.le, ht.le, hs⟩
  obtain ⟨δ, hδ, hδbound⟩ := Metric.eventually_nhds_iff.mp hSmall
  refine ⟨L, hL, δ, hδ, fun μ hμ hμδ => ?_⟩
  obtain ⟨hμ₁, hE, hT, hS⟩ := hδbound (show dist μ 0 < δ by simpa [Real.dist_eq, abs_of_nonneg hμ] using hμδ)
  refine ⟨hE, hT, ?_, hS⟩
  have hBC : b μ ≤ ENNReal.ofReal C :=
    ENNReal.ofReal_le_ofReal (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hμ₁.le hC)
  have hCost : periodicResidualSize c s K (b μ) (b μ) ≤ M * (b μ * b μ) := by
    unfold periodicResidualSize M
    refine (add_le_add (mul_le_mul_right (mul_le_mul_left (valueResidualConstant_mono c s
      (mul_le_mul_right hBC K)) _) _) le_rfl).trans_eq ?_
    ring
  refine hCost.trans ?_
  rw [← ENNReal.ofReal_toReal hM.ne]
  unfold b
  rw [← ENNReal.ofReal_mul (mul_nonneg hC hμ), ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ = (M.toReal * C^2) * μ^2 := by ring
    _ ≤ ((1 - 1 / 2) * L) * μ^2 :=
      mul_le_mul_of_nonneg_right (by unfold L; linarith) (sq_nonneg _)
    _ = _ := by ring

end QG.Scalar.Geometry.AuxiliaryPrice
