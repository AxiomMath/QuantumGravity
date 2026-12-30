import QG.Scalar.Dynamics.Einstein.Rotations.MiddleInput
import QG.Scalar.Geometry.Flow.ForcedRelative

/-! Weighted label bounds for the fitted impulse and its incident sums. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Fields Einstein
open QG.Scalar.Geometry.Dirichlet (normAmp_sub_le_add)
open private weighted_amp_add normAmp_add_bound from QG.Scalar.Integration.Calibration.CutWeylDriftBudget
open private weightAmp_real_smul from QG.Scalar.Fields.Operators.MarkedMovingDisplacement
open private normAmp_real_smul from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient

set_option autoImplicit false

theorem broad_input_add {b : ℕ → ℝ} {x y : ℕ → Amp}
    (hx : MiddleInput b x) (hy : MiddleInput b y) :
    MiddleInput b (fun n => x n + y n) := by
  refine ⟨fun n => amplitude_add (hx.valid n) (hy.valid n), ?_, ?_⟩
  · intro n m
    rw [weighted_amp_add]
    exact amplitude_add (hx.weighted n m) (hy.weighted n m)
  · intro m
    obtain ⟨D, hD, hxM⟩ := hx.size m
    obtain ⟨E, hE, hyM⟩ := hy.size m
    refine ⟨D+E, add_nonneg hD hE, ?_⟩
    filter_upwards [hxM, hyM] with n hxN hyN
    rw [weighted_amp_add, add_mul]
    exact (normAmp_add_bound (hx.weighted n m) (hy.weighted n m)).trans (add_le_add hxN hyN)

theorem broad_input_sub {b : ℕ → ℝ} {x y : ℕ → Amp}
    (hx : MiddleInput b x) (hy : MiddleInput b y) :
    MiddleInput b (fun n => x n - y n) := by
  refine ⟨fun n => amplitude_sub (hx.valid n) (hy.valid n), ?_, ?_⟩
  · intro n m
    rw [weightAmp_sub]
    exact amplitude_sub (hx.weighted n m) (hy.weighted n m)
  · intro m
    obtain ⟨D, hD, hxM⟩ := hx.size m
    obtain ⟨E, hE, hyM⟩ := hy.size m
    refine ⟨D+E, add_nonneg hD hE, ?_⟩
    filter_upwards [hxM, hyM] with n hxN hyN
    rw [weightAmp_sub, add_mul]
    exact (normAmp_sub_le_add (hx.weighted n m) (hy.weighted n m)).trans (add_le_add hxN hyN)

theorem broad_input_shear {c : Constants} (A : Shear c) {L b : ℕ → ℝ} {x : ℕ → Amp}
    (hp : ∀ n, 0 < L n) (hb : Tendsto b atTop (𝓝 0)) (hx : MiddleInput b x) :
    MiddleInput b (fun n => responseLargeKickCenterLabel A (hp n) (x n)) := by
  have hValid (n : ℕ) := newtonFittedCenter_amplitudes A (hp n) (hx.valid n) (hx.weighted n)
  refine ⟨fun n => (hValid n).1, fun n => (hValid n).2.2.1, ?_⟩
  intro m
  obtain ⟨D, hD, hLow⟩ := hx.size m
  obtain ⟨E, hE, hHigh⟩ := hx.size (m+2)
  obtain ⟨K, hK, hCenter⟩ := newtonFittedCenter_weighted A m
  have hScale : Tendsto (fun n => E*b n) atTop (𝓝 0) := by
    simpa only [mul_zero] using hb.const_mul E
  refine ⟨D+K*E, by positivity, ?_⟩
  filter_upwards [hLow, hHigh, hScale.eventually_lt_const zero_lt_one] with n hlo hhi hs
  let q := normAmp (weightAmp (labelWeight (m+2)) (x n))
  have hq₀ : 0 ≤ q := Real.sqrt_nonneg _
  have hq₁ : q ≤ 1 := hhi.trans hs.le
  have hSquare : q^2 ≤ q := by
    nlinarith only [mul_nonneg hq₀ (sub_nonneg.mpr hq₁)]
  calc
    _ ≤ normAmp (weightAmp (labelWeight m) (x n)) + K*q^2 :=
      (hCenter (hp n) (hx.valid n) (hx.weighted n m) (hx.weighted n (m+2))).2
    _ ≤ D*b n + K*(E*b n) :=
      add_le_add hlo (mul_le_mul_of_nonneg_left (hSquare.trans hhi) hK)
    _ = _ := by ring

theorem broad_input_label (c : Constants) (b : ℕ → ℝ) (z : Label) :
    MiddleInput (fun n => |b n|) (fun n => b n • amplitude c.hbar z) := by
  have hAmp := amplitude_valid c.quantum z
  have hWeighted (m : ℕ) := weighted_amplitude_valid m c.quantum z
  refine ⟨fun n => line_valid hAmp (b n), ?_, ?_⟩
  · intro n m
    rw [weightAmp_real_smul]
    exact line_valid (hWeighted m) (b n)
  · intro m
    refine ⟨normAmp (weightAmp (labelWeight m) (amplitude c.hbar z)),
      Real.sqrt_nonneg _, Eventually.of_forall fun n => ?_⟩
    rw [weightAmp_real_smul, normAmp_real_smul _ (hWeighted m), mul_comm]

end QG.Scalar.Dynamics.Radiation
