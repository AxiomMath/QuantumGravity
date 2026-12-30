import QG.Scalar.Geometry.Flow.EinsteinTransport

/-! Negative test weights dualize against the corresponding positive physical energy weight. -/

noncomputable section

open MeasureTheory Set
open scoped ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Geometry

set_option autoImplicit false

private theorem flightFrameTime_weighted_of_bound {f : Amp} (hf : Amplitude f)
    {w : Space3 → ℝ} (hw : Measurable w) {B : ℝ} (hB : ∀ k, |w k| ≤ B) :
    Amplitude (weightedAmp f w) ∧ normAmp (weightedAmp f w) ≤ B * normAmp f := by
  have he : xWeight 0 f = f := by
    funext k
    simp [xWeight, weightedAmp]
  have hf₀ : X 0 f := by simpa only [X, he] using hf
  simpa only [xNorm, he] using
    weighted_amplitude_of_X hf₀ hw (fun k => by simpa only [pow_zero, mul_one] using hB k)

private theorem flightFrameTime_weighted_physical (c : Constants) (m : ℕ)
    {v : Amp} (hv : AmpCore c v) :
    Amplitude (xWeight m (toAmp c v)) ∧
      normAmp (xWeight m (toAmp c v)) ≤
        max ((2 : ℝ) ^ m) (Real.sqrt c.hbar)⁻¹ * (normAmp (toAmp c v) + xNorm m v) := by
  let s : Set Space3 := {k | ‖k‖ ≤ 1}
  let p := s.indicator (fun k => bracket k ^ m)
  let q := sᶜ.indicator (fun k => (Real.sqrt (c.hbar * ‖k‖))⁻¹)
  have hs : MeasurableSet s := measurableSet_le measurable_norm measurable_const
  have hp : Measurable p :=
    (show Measurable (fun k => bracket k ^ m) by unfold bracket; fun_prop).indicator hs
  have hq : Measurable q :=
    (show Measurable (fun k : Space3 => (Real.sqrt (c.hbar * ‖k‖))⁻¹) by fun_prop).indicator hs.compl
  have hpBound (k : Space3) : |p k| ≤ (2 : ℝ) ^ m := by
    by_cases hk : k ∈ s
    · have hkNorm : ‖k‖ ≤ 1 := hk
      have hBracket : bracket k ≤ 2 := by
        apply Real.sqrt_le_iff.mpr
        refine ⟨by norm_num, ?_⟩
        calc
          1 + ‖k‖ ^ 2 ≤ 1 + (1 : ℝ) ^ 2 :=
            add_le_add_right (pow_le_pow_left₀ (norm_nonneg k) hkNorm 2) 1
          _ ≤ (2 : ℝ) ^ 2 := by norm_num
      have hNonneg : 0 ≤ bracket k := Real.sqrt_nonneg _
      simp only [p, indicator_of_mem hk, abs_of_nonneg (pow_nonneg hNonneg _)]
      exact pow_le_pow_left₀ hNonneg hBracket _
    · simp only [p, indicator_of_notMem hk, abs_zero]
      positivity
  have hqBound (k : Space3) : |q k| ≤ (Real.sqrt c.hbar)⁻¹ := by
    by_cases hk : k ∈ s
    · simp only [q, indicator_of_notMem (notMem_compl_iff.mpr hk), abs_zero]
      positivity
    · have hkNorm : 1 ≤ ‖k‖ := (lt_of_not_ge (show ¬ ‖k‖ ≤ 1 from hk)).le
      have hRoot := Real.sqrt_le_sqrt (le_mul_of_one_le_right c.quantum.le hkNorm)
      have hRootPos := Real.sqrt_pos.2 c.quantum
      have hk' : k ∈ sᶜ := hk
      simp only [q, indicator_of_mem hk', abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
      exact (inv_le_inv₀ (hRootPos.trans_le hRoot) hRootPos).mpr hRoot
  let u := weightedAmp (toAmp c v) p
  let w := weightedAmp (xWeight m v) q
  have hu : Amplitude u ∧ normAmp u ≤ (2 : ℝ) ^ m * normAmp (toAmp c v) :=
    flightFrameTime_weighted_of_bound hv.2 hp hpBound
  have hw : Amplitude w ∧ normAmp w ≤ (Real.sqrt c.hbar)⁻¹ * xNorm m v :=
    flightFrameTime_weighted_of_bound (hv.1 m) hq hqBound
  have hSplit : xWeight m (toAmp c v) = u + w := by
    funext k
    by_cases hk : k ∈ s
    · simp [u, w, p, q, xWeight, weightedAmp, hk]
    · simp [u, w, p, q, xWeight, toAmp, weightedAmp, hk, smul_smul, mul_comm]
  rw [hSplit]
  have hSum := amplitude_add hu.1 hw.1
  refine ⟨hSum, ?_⟩
  calc
    normAmp (u + w) ≤ normAmp u + normAmp w := by
      rw [← ampLp_norm hSum, ampLp_add hu.1 hw.1, ← ampLp_norm hu.1, ← ampLp_norm hw.1]
      exact norm_add_le _ _
    _ ≤ (2 : ℝ) ^ m * normAmp (toAmp c v) + (Real.sqrt c.hbar)⁻¹ * xNorm m v :=
      add_le_add hu.2 hw.2
    _ ≤ _ := by
      rw [mul_add]
      exact add_le_add
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _))

theorem flight_frame_time_dual_bound (c : Constants) (m : ℕ) :
    ∃ C ≥ (1:ℝ), ∀ {f : Amp}, Amplitude f → ∀ {v : Amp}, AmpCore c v →
      ‖pairAmp f (toAmp c v)‖ ≤
        normAmp (weightedAmp f (fun k => (bracket k)⁻¹ ^ m)) *
          (C * (normAmp (toAmp c v) + xNorm m v)) := by
  refine ⟨max ((2 : ℝ) ^ m) (Real.sqrt c.hbar)⁻¹,
    (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)).trans (le_max_left _ _), ?_⟩
  intro f hf v hv
  let r (k : Space3) := (bracket k)⁻¹ ^ m
  have hBracket (k : Space3) : 1 ≤ bracket k :=
    Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg _))
  have hr : Measurable r := by dsimp [r, bracket]; fun_prop
  have hrAmp : Amplitude (weightedAmp f r) := by
    refine (flightFrameTime_weighted_of_bound hf hr (B := 1) (fun k => ?_)).1
    have hInv : 0 ≤ (bracket k)⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
    change |(bracket k)⁻¹ ^ m| ≤ 1
    rw [abs_of_nonneg (pow_nonneg hInv _)]
    exact pow_le_one₀ hInv (inv_le_one_of_one_le₀ (hBracket k))
  obtain ⟨hWeight, hNorm⟩ := flightFrameTime_weighted_physical c m hv
  have hPair : pairAmp f (toAmp c v) =
      pairAmp (weightedAmp f r) (xWeight m (toAmp c v)) := by
    apply integral_congr_ae
    refine ae_of_all _ fun k => Finset.sum_congr rfl fun a _ => ?_
    have hCancel : r k * bracket k ^ m = 1 := by
      have hPos : 0 < bracket k := zero_lt_one.trans_le (hBracket k)
      change (bracket k)⁻¹ ^ m * bracket k ^ m = 1
      rw [← mul_pow, inv_mul_cancel₀ hPos.ne', one_pow]
    simp only [weightedAmp, xWeight, Pi.smul_apply, Complex.real_smul, map_mul, Complex.conj_ofReal]
    rw [mul_mul_mul_comm, ← Complex.ofReal_mul, hCancel, Complex.ofReal_one, one_mul]
  rw [hPair]
  exact (pair_bound hrAmp hWeight).trans (mul_le_mul_of_nonneg_left hNorm (Real.sqrt_nonneg _))

end QG.Scalar.Fields
