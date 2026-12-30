import QG.Scalar.Dynamics.Radiation.Shares.BroadSharePrimitive
import QG.Scalar.Dynamics.Radiation.SoftModes.ClosingListJetCoefficient
import QG.Scalar.Dynamics.Radiation.Shares.LargeBroadShareRate

/-! Stability of the coefficient error under transport and its use in the
physical energy estimate. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Fields
open QG.Scalar.Geometry (xNorm_smul xNorm_zero x_smul x_zero)
open private toAmp_zero from QG.Scalar.Fields.Operators.Restart
open private normAmp_real_smul from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient
open private toAmp_smul_eq from QG.Scalar.Geometry.Flow.TangentAmplitude
open private centre_bound_congr centre_sub_bound from
  QG.Scalar.Dynamics.Radiation.Counting.LargeClassicalReturn
open private closingJetError_of_bound closingJetError_flight_add from
  QG.Scalar.Dynamics.Radiation.SoftModes.ClosingListJetCoefficient

set_option autoImplicit false

variable {c : Constants} {u v : ℕ → Amp}

theorem BroadCoefficientError.zero (c : Constants) : BroadCoefficientError c 0 := by
  intro m
  refine ⟨Eventually.of_forall fun n => ?_, ?_⟩
  · simp only [Pi.zero_apply, toAmp_zero]
    exact ⟨zero_amplitude, x_zero m⟩
  · simpa only [Pi.zero_apply, toAmp_zero, normAmp_zero, xNorm_zero, add_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))

theorem BroadCoefficientError.congr (h : BroadCoefficientError c u)
    (he : ∀ᶠ n in atTop, u n =ᵐ[volume] v n) : BroadCoefficientError c v := by
  intro m
  apply closingJetError_of_bound (ε := fun n => normAmp (toAmp c (u n)) + xNorm m (u n))
    ?_ (h m).2
  filter_upwards [(h m).1, he] with n hn hEq
  exact centre_bound_congr m hEq ⟨hn.1, hn.2, le_rfl⟩

theorem BroadCoefficientError.flight_add (h : BroadCoefficientError c u) (T : ℝ)
    (g : BroadCoefficientError c v) :
    BroadCoefficientError c (fun n => freeFlight T (u n) + v n) :=
  fun m => closingJetError_flight_add T (h m) (g m)

/-- A vanishing error in the reference coefficient preserves the quadratic
energy remainder after multiplying by the squared signal. -/
theorem broad_small_energy_of_coefficient {c : Constants} {b : ℕ → ℝ} {y v u : ℕ → Amp}
    (hy : BroadSmall b (fun n => y n - (b n)^2 • v n))
    (he : BroadCoefficientError c (fun n => toEnergy c (v n) - u n)) :
    ∀ m, ∃ η : ℕ → ℝ, Tendsto η atTop (𝓝 0) ∧ ∀ᶠ n in atTop,
      let δ := toEnergy c (y n) - (b n)^2 • u n
      Amplitude (toAmp c δ) ∧ X m δ ∧
        normAmp (toAmp c δ) + xNorm m δ ≤ (b n)^2*η n := by
  intro m
  obtain ⟨ε, hε, hFit⟩ := broad_small_energy (u := fun n => toEnergy c (v n)) hy
    (Eventually.of_forall fun _ => EventuallyEq.rfl) m
  let z (n : ℕ) := toEnergy c (v n) - u n
  let Q (n : ℕ) := normAmp (toAmp c (z n)) + xNorm m (z n)
  have hz : ClosingJetError c m z := he m
  refine ⟨fun n => ε n + Q n, by simpa only [add_zero] using hε.add hz.2, ?_⟩
  filter_upwards [hFit, hz.1] with n hFit hValid
  intro δ
  let a := -(b n ^ 2)
  have hScale : Amplitude (toAmp c (a • z n)) ∧ X m (a • z n) ∧
      normAmp (toAmp c (a • z n)) + xNorm m (a • z n) ≤ (b n)^2 * Q n := by
    rw [toAmp_smul_eq, normAmp_real_smul _ hValid.1, xNorm_smul _ hValid.2]
    dsimp only [a, Q]
    rw [abs_neg, abs_of_nonneg (sq_nonneg _), ← mul_add]
    exact ⟨line_valid hValid.1 _, x_smul _ hValid.2, le_rfl⟩
  have hEq : (toEnergy c (y n) - (b n)^2 • toEnergy c (v n)) - a • z n = δ := by
    dsimp only [a, z, δ]
    rw [neg_smul, smul_sub]
    abel
  rw [← hEq, mul_add]
  exact centre_sub_bound m hFit hScale

end QG.Scalar.Dynamics.Radiation
