import QG.Scalar.Fields.Energy.Traces.PhysicalTraceNativeEnergyPlateauPrice
import QG.Scalar.Fields.Energy.Traces.PhysicalTraceNativeNormalizerJets

/-! The smooth positive floor has controlled first and second derivatives. -/

noncomputable section
open Filter Metric Set ContinuousLinearMap
open scoped ContDiff Topology

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Canonical.BH.FractionSymbol
open ScalarModel.BH (Schedule r)
open private nativeNormalizerFloor from QG.Scalar.Fields.Energy.Traces.PhysicalTraceNativeLocalization
open private transition_jet_bound from QG.Scalar.Fields.Energy.Traces.PhysicalTraceNativeEnergyPlateauPrice
open private tubeRatio_subpower_const tubeRatio_subpower_add tubeRatio_subpower_mul
  tubeRatio_subpower_pow from QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubeRatioGrowth

set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 4096

private theorem norm_iteratedFDeriv_add_const_pos {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] (D : X → ℝ) (a : ℝ)
    (n : ℕ) (hn : 1 ≤ n) (x : X) :
    ‖iteratedFDeriv ℝ n (fun v => D v + a) x‖ = ‖iteratedFDeriv ℝ n D x‖ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  rw [← norm_iteratedFDeriv_fderiv, ← norm_iteratedFDeriv_fderiv]
  have h : fderiv ℝ (fun v => D v + a) = fderiv ℝ D :=
    funext fun _ => fderiv_add_const a
  rw [h]

/-- Uniform first and second derivative power bound for the regularized
normalizer from the original order-zero through order-two envelope. -/
theorem physicalTrace_nativeNormalizerFloor_price :
    ∃ C ≥ (1 : ℝ), ∀ {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
      {δ K : ℝ}, 0 < δ → δ ≤ 1 → 1 ≤ K →
      ∀ (D : X → ℝ), ContDiff ℝ 2 D → ∀ w,
      (∀ n ≤ 2, ‖iteratedFDeriv ℝ n D w‖ ≤ K) →
      ∀ n, 1 ≤ n → n ≤ 2 →
      ‖iteratedFDeriv ℝ n (nativeNormalizerFloor δ ∘ D) w‖ ≤
        (8 * C * (K + 1) * (δ⁻¹ * K)^2) ^ n := by
  obtain ⟨C, hC, hθ⟩ := transition_jet_bound
  refine ⟨C, hC, ?_⟩
  intro X _ _ δ K hδ hδ₁ hK D hD w hDj n hn hn₂
  let a (v : X) := D v - δ
  let x (v : X) := δ⁻¹ • a v
  let q := Real.smoothTransition ∘ x
  let P := δ⁻¹ * K
  have hP : 1 ≤ P := one_le_mul_of_one_le_of_one_le
    ((one_le_inv₀ hδ).mpr hδ₁) hK
  have ha : ContDiff ℝ 2 a := hD.sub contDiff_const
  have hx : ContDiff ℝ 2 x := ha.const_smul _
  have hq : ContDiff ℝ 2 q := Real.smoothTransition.contDiff.comp hx
  have hapos (k : ℕ) (hk : 1 ≤ k) (hk₂ : k ≤ 2) :
      ‖iteratedFDeriv ℝ k a w‖ ≤ K := by
    change ‖iteratedFDeriv ℝ k (fun v => D v + (-δ)) w‖ ≤ K
    rw [norm_iteratedFDeriv_add_const_pos D (-δ) k hk]
    exact hDj k hk₂
  have haBound (k : ℕ) (hk : k ≤ 2) : ‖iteratedFDeriv ℝ k a w‖ ≤ K + 1 := by
    by_cases h0 : k = 0
    · rw [h0, norm_iteratedFDeriv_zero]
      have h0' := hDj 0 (by decide)
      rw [norm_iteratedFDeriv_zero] at h0'
      exact (norm_sub_le _ _).trans (add_le_add h0' ((Real.norm_of_nonneg hδ.le).trans_le hδ₁))
    · exact (hapos k (Nat.one_le_iff_ne_zero.mpr h0) hk).trans (by linarith)
  have hqBound (k : ℕ) (hk : k ≤ 2) :
      ‖iteratedFDeriv ℝ k q w‖ ≤ 2 * C * P^2 := by
    refine (norm_iteratedFDeriv_comp_le (N := 2) (D := P) Real.smoothTransition.contDiff hx
      (by exact_mod_cast hk) w (fun i hi => hθ i (hi.trans hk) (x w)) ?_).trans ?_
    · intro i hi hik
      have hi₂ := hik.trans hk
      have ha' := (ha.of_le (show (i : ℕ∞ω) ≤ 2 by exact_mod_cast hi₂)).contDiffAt (x := w)
      change ‖iteratedFDeriv ℝ i (δ⁻¹ • a) w‖ ≤ P ^ i
      rw [iteratedFDeriv_const_smul_apply ha', norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hδ.le)]
      exact (mul_le_mul_of_nonneg_left (hapos i hi hi₂) (inv_nonneg.mpr hδ.le)).trans
        (le_self_pow₀ hP (by omega))
    · have hfac : (k.factorial : ℝ) ≤ 2 := by
        have h := Nat.factorial_le hk
        norm_num at h
        exact_mod_cast h
      exact mul_le_mul (mul_le_mul_of_nonneg_right hfac (show 0 ≤ C by linarith))
        (pow_le_pow_right₀ hP hk) (by positivity) (by positivity)
  have heq : nativeNormalizerFloor δ ∘ D = fun v => q v * a v + δ := by
    funext v
    simp only [Function.comp_apply, nativeNormalizerFloor, q, x, a, smul_eq_mul, div_eq_inv_mul]
    rw [add_comm]
  rw [heq, norm_iteratedFDeriv_add_const_pos _ δ n hn]
  refine (norm_iteratedFDeriv_mul_le hq ha w (by exact_mod_cast hn₂)).trans ?_
  have hSum : ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) = (2 : ℝ)^n := by
    exact_mod_cast Nat.sum_range_choose n
  have h2n : (2 : ℝ)^n ≤ 4 := by
    exact (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hn₂).trans (by norm_num)
  have hBase : 1 ≤ 8 * C * (K + 1) * P ^ 2 :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) hC) (by linarith))
      (one_le_pow₀ hP)
  calc
    _ ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (2 * C * P^2) * (K + 1) := by
      apply Finset.sum_le_sum
      intro i hi
      have hi' := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul
        (hqBound i (hi'.trans hn₂)) (haBound (n - i) (by omega)) (norm_nonneg _) (by positivity))
        (Nat.cast_nonneg _)
    _ = (2 : ℝ)^n * (2 * C * P^2) * (K + 1) := by
      rw [← hSum, Finset.sum_mul, Finset.sum_mul]
    _ ≤ 4 * (2 * C * P^2) * (K + 1) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2n (by positivity)) (by positivity)
    _ = 8 * C * (K + 1) * P^2 := by ring
    _ ≤ _ := le_self_pow₀ hBase (by omega)

/-- The reciprocal-floor derivative base is subpower in the reciprocal
floor and the original normalizer envelope. -/
theorem physicalTrace_nativeNormalizerFloor_price_subpower {δ K : ℕ → ℝ} (C : ℝ)
    (hδ : subpower atTop r (fun j => (δ j)⁻¹) 0) (hK : subpower atTop r K 0) :
    subpower atTop r (fun j => 8 * C * (K j + 1) * ((δ j)⁻¹ * K j)^2) 0 :=
  tubeRatio_subpower_mul (tubeRatio_subpower_mul (tubeRatio_subpower_const _)
    (tubeRatio_subpower_add hK (tubeRatio_subpower_const _)))
    (tubeRatio_subpower_pow (tubeRatio_subpower_mul hδ hK) 2)

/-- A single order-zero through order-two bound on the full energy ball,
using the collar's actual derivative and probe prices. -/
def physicalTraceNativeNormalizerBallPrice (edge profiles cap aperture probes : ℝ) : ℝ :=
  1 + 2 * (2 * Real.pi) ^ 3 * edge⁻¹ * profiles ^ 3 * cap ^ 2 *
    (1 + aperture) * (1 + probes) ^ 2

/-- The original denominator and its derivatives have this common
translation-independent bound on the larger energy ball. -/
theorem physicalTrace_nativeNormalizer_ball_envelope {s : Schedule} {j : ℕ}
    (S : Stage s j) {U M : ℝ} (B : NativeCollarBankCostThrough 2 S M) :
    let C := physicalTraceNativeNormalizerBallPrice S.edge (registeredTraceProbePrice S)
      U B.aperture (nativeCollarProbePrice S)
    1 ≤ C ∧ ∀ z : SignedFreeNativeEnergy (s.band j), ‖z‖ ≤ U → ∀ n ≤ 2,
      ‖iteratedFDeriv ℝ n (physicalTraceNativeNormalizer S) z‖ ≤ C := by
  intro C
  let K := registeredTraceProbePrice S
  let P := nativeCollarProbePrice S
  have hK : 0 ≤ K := registeredTraceProbePrice_nonneg S
  have hP : 0 ≤ P := nativeCollarProbePrice_nonneg S
  have hA := B.apertureNonneg
  have he := inv_nonneg.mpr S.edgePositive.le
  let V := 2 * (2 * Real.pi) ^ 3 * S.edge⁻¹ * K ^ 3 * U ^ 2
  have hV : 0 ≤ V := by dsimp only [V]; positivity
  have hC : C = 1 + V * (1 + B.aperture) * (1 + P) ^ 2 := rfl
  refine ⟨by rw [hC]; exact le_add_of_nonneg_right (by positivity), fun z hz n hn => ?_⟩
  have h := physicalTrace_nativeNormalizer_ball_jets S B n hn z hz
  have hFactor : (if n = 0 then 1 else B.aperture) ≤ 1 + B.aperture := by
    split
    · exact le_add_of_nonneg_right hA
    · exact le_add_of_nonneg_left zero_le_one
  have hPow : P ^ n ≤ (1 + P) ^ 2 :=
    (pow_le_pow_left₀ hP (le_add_of_nonneg_left zero_le_one) n).trans
      (pow_le_pow_right₀ (le_add_of_nonneg_right hP) hn)
  calc
    _ ≤ V * ((if n = 0 then 1 else B.aperture) * P ^ n) := by
      refine h.trans_eq ?_
      dsimp only [V, K, P]
      rw [div_eq_mul_inv, inv_div]
      ring
    _ ≤ V * ((1 + B.aperture) * (1 + P) ^ 2) := mul_le_mul_of_nonneg_left
      (mul_le_mul hFactor hPow (pow_nonneg hP _) (by positivity)) hV
    _ ≤ C := by rw [hC, mul_assoc V]; exact le_add_of_nonneg_left zero_le_one

/-- The aperture envelope is subpower at fixed derivative order from the
registered prices for the displayed factors. -/
theorem physicalTrace_nativeNormalizer_ball_envelope_subpower {e K U A P : ℕ → ℝ}
    (he : subpower atTop r (fun j => (e j)⁻¹) 0)
    (hK : subpower atTop r K 0) (hU : subpower atTop r U 0)
    (hA : subpower atTop r A 0) (hP : subpower atTop r P 0) :
    subpower atTop r (fun j => physicalTraceNativeNormalizerBallPrice (e j) (K j) (U j) (A j) (P j)) 0 :=
  tubeRatio_subpower_add (tubeRatio_subpower_const 1)
    (tubeRatio_subpower_mul (tubeRatio_subpower_mul
      (tubeRatio_subpower_mul (tubeRatio_subpower_mul (tubeRatio_subpower_mul
        (tubeRatio_subpower_const _) he) (tubeRatio_subpower_pow hK 3)) (tubeRatio_subpower_pow hU 2))
      (tubeRatio_subpower_add (tubeRatio_subpower_const 1) hA))
      (tubeRatio_subpower_pow (tubeRatio_subpower_add (tubeRatio_subpower_const 1) hP) 2))

/-- The normalization floor transfers between the upper-band label and
a nearby compressed label at the common ball price. With a four-floor
margin and error bounded by one floor, the target has strict room for
the original quotient germ. -/
theorem physicalTrace_nativeNormalizer_transfer {s : Schedule} {j : ℕ}
    (S : Stage s j) {M R δ : ℝ} (B : NativeCollarBankCostThrough 2 S M) (hδ : 0 < δ)
    (u v : SignedFreeNativeEnergy (s.band j)) (hu : ‖u‖ ≤ R) (hv : ‖v‖ ≤ R)
    (hFloor : 4 * δ ≤ physicalTraceNativeNormalizer S u)
    (hNear : physicalTraceNativeNormalizerBallPrice S.edge (registeredTraceProbePrice S)
      R B.aperture (nativeCollarProbePrice S) * ‖v - u‖ ≤ δ) :
    2 * δ < physicalTraceNativeNormalizer S v := by
  let D := physicalTraceNativeNormalizer S
  let C := physicalTraceNativeNormalizerBallPrice S.edge (registeredTraceProbePrice S)
    R B.aperture (nativeCollarProbePrice S)
  let energyBall := closedBall (0 : SignedFreeNativeEnergy (s.band j)) R
  have hD := physicalTrace_nativeNormalizer_contDiff S
  have hPrice := (physicalTrace_nativeNormalizer_ball_envelope S (U := R) B).2
  have hDeriv (z : SignedFreeNativeEnergy (s.band j)) (hz : z ∈ energyBall) :
      ‖fderiv ℝ D z‖ ≤ C := by
    rw [← norm_iteratedFDeriv_one]
    exact hPrice z (mem_closedBall_zero_iff.mp hz) 1 (by decide)
  have h := Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun z (_ : z ∈ energyBall) => hD.differentiable (by decide) z)
    hDeriv (convex_closedBall _ _) (mem_closedBall_zero_iff.mpr hu) (mem_closedBall_zero_iff.mpr hv)
  have hLoss := h.trans hNear
  rw [Real.norm_eq_abs, abs_le] at hLoss
  change 2 * δ < D v
  linarith only [hFloor, hLoss.1, hδ]

end QG.Scalar.Fields
