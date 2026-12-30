import QG.Scalar.Fields.Flight.Time.FlightFrameTimeRapid
import QG.Scalar.Measurements.Stations.Waves.StationWaveTimeColumn
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! Uniform decay from a common bound on the time derivatives of a column. -/

noncomputable section

open MeasureTheory Set
open scoped ContDiff Interval

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

open private timeFourier_derivative_norm from QG.Scalar.Fields.Flight.Time.FlightFrameTimeRapid

theorem stationWardColumnDecay {T : ℝ} (ht : 0 < T) (n : ℕ) :
    ∃ A > (0:ℝ), ∀ {f : ℝ → ℂ}, ContDiff ℝ ∞ f → tsupport f ⊆ Ioo 0 T →
      ∀ {M : ℝ}, 0 ≤ M → (∀ j ≤ n, ∀ t ∈ Icc 0 T, ‖iteratedDeriv j f t‖ ≤ M) →
      ∀ k : ℤ, (1+|(k:ℝ)|)^n *
        ‖∫ t in (0:ℝ)..T, f t * ((Real.sqrt T)⁻¹ • (fourier k (t : AddCircle T) : ℂ))‖ ≤
        A*M := by
  let c := 2 * Real.pi / T
  have hc : 0 < c := by dsimp only [c]; positivity
  have hRaw (m : ℕ) : ∀ {f : ℝ → ℂ}, ContDiff ℝ ∞ f → tsupport f ⊆ Ioo 0 T →
      ∀ {M : ℝ}, (∀ j ≤ m, ∀ t ∈ Icc 0 T, ‖iteratedDeriv j f t‖ ≤ M) →
      ∀ k : ℤ, (1+|(k:ℝ)|)^m * ‖∫ t in (0:ℝ)..T, f t * fourier k (t : AddCircle T)‖ ≤
        T * (1+c⁻¹)^m * M := by
    induction m with
    | zero =>
      intro f _ _ M hBudget k
      have hBound (t : ℝ) (h : t ∈ uIoc 0 T) : ‖f t * fourier k (t : AddCircle T)‖ ≤ M := by
        rw [uIoc_of_le ht.le] at h
        rw [norm_mul, fourier_apply, Circle.norm_coe, mul_one]
        simpa only [iteratedDeriv_zero] using hBudget 0 le_rfl t (Ioc_subset_Icc_self h)
      simpa only [pow_zero, one_mul, mul_one, sub_zero, abs_of_pos ht, mul_comm M T]
        using intervalIntegral.norm_integral_le_of_norm_le_const hBound
    | succ m ih =>
      intro f hf hs M hBudget k
      obtain ⟨hfDiff, hfDeriv⟩ := contDiff_infty_iff_deriv.mp hf
      have hBudgetDeriv (j : ℕ) (hj : j ≤ m) (t : ℝ) (h : t ∈ Icc 0 T) :
          ‖iteratedDeriv j (deriv f) t‖ ≤ M := by
        rw [← iteratedDeriv_succ']
        exact hBudget (j + 1) (Nat.succ_le_succ hj) t h
      have hBasic := ih hf hs (fun j hj => hBudget j (Nat.le.step hj)) k
      have hHigher := ih hfDeriv (tsupport_deriv_subset.trans hs) hBudgetDeriv k
      have hZero : f 0 = 0 :=
        image_eq_zero_of_notMem_tsupport (fun h => (lt_irrefl 0) (hs h).1)
      have hEnd : f T = 0 :=
        image_eq_zero_of_notMem_tsupport (fun h => (lt_irrefl T) (hs h).2)
      have hFourier := timeFourier_derivative_norm ht k
        (fun t _ => (hfDiff t).hasDerivAt) hfDeriv.continuous.continuousOn hZero hEnd
      let J := ‖∫ t in (0:ℝ)..T, f t * fourier k (t : AddCircle T)‖
      let W := (1+|(k:ℝ)|)^m
      change W * (1+|(k:ℝ)|) * J ≤ _
      calc
        _ = W * J + c⁻¹ * (W * (c * |(k:ℝ)| * J)) := by
          field_simp [hc.ne']
        _ ≤ T * (1+c⁻¹)^m * M + c⁻¹ * (T * (1+c⁻¹)^m * M) := by
          rw [← hFourier]
          exact add_le_add hBasic (mul_le_mul_of_nonneg_left hHigher (inv_nonneg.mpr hc.le))
        _ = _ := by rw [pow_succ]; ring
  let scale := (Real.sqrt T)⁻¹
  have hScale : 0 < scale := inv_pos.mpr (Real.sqrt_pos.mpr ht)
  refine ⟨scale * (T * (1+c⁻¹)^n), by positivity, ?_⟩
  intro f hf hs M _ hBudget k
  have hNorm :
      ‖∫ t in (0:ℝ)..T, f t * ((Real.sqrt T)⁻¹ • (fourier k (t : AddCircle T) : ℂ))‖ =
        scale * ‖∫ t in (0:ℝ)..T, f t * fourier k (t : AddCircle T)‖ := by
    change ‖∫ t in (0:ℝ)..T, f t * (scale • (fourier k (t : AddCircle T) : ℂ))‖ = _
    simp_rw [mul_smul_comm]
    rw [intervalIntegral.integral_smul, norm_smul, Real.norm_of_nonneg hScale.le]
  rw [hNorm, mul_left_comm, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hRaw n hf hs hBudget k) hScale.le

end QG.Scalar.Measurements.Stations
