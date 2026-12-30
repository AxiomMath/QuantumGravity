import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import QG.Scalar.Measurements.Stations.Cells.StationCellL2

/-! Squared-integral estimates for derivatives of sums on disjoint cells. -/

open Function MeasureTheory Set
open scoped ContDiff Interval

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

theorem stationCellJetIntegral {ι : Type} [Fintype ι] (F : ι → ℝ → ℝ)
    (hF : ∀ i, ContDiff ℝ ∞ (F i)) {a b : ι → ℝ}
    (hs : ∀ i, tsupport (F i) ⊆ Set.Ioo (a i) (b i))
    (hp : ∀ i j, i ≠ j → Disjoint (Set.Ioo (a i) (b i)) (Set.Ioo (a j) (b j)))
    {w : ℝ} (hw : ∀ i, a i < b i ∧ b i - a i ≤ w)
    (l : ℕ) {A : ℝ} {q : ι → ℝ} (hq : ∀ i, 0 ≤ q i)
    (h : ∀ i x, |iteratedDeriv l (F i) x| ≤ A * Real.sqrt (q i)) :
    let G := fun x => ∑ i, F i x
    Integrable (fun x => (iteratedDeriv l G x)^2) ∧
      (∫ x, (iteratedDeriv l G x)^2) ≤ w * A^2 * ∑ i, q i := by
  classical
  intro G
  let D (i : ι) := iteratedDeriv l (F i)
  have hSupport (i : ι) (n : ℕ) : tsupport (iteratedDeriv n (F i)) ⊆ Ioo (a i) (b i) := by
    induction n with
    | zero => simpa only [iteratedDeriv_zero] using hs i
    | succ n ih =>
      rw [iteratedDeriv_succ]
      exact tsupport_deriv_subset.trans ih
  have hZero (i : ι) {x : ℝ} (hx : x ∉ Ioo (a i) (b i)) : D i x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun hx' => hx (hSupport i l hx'))
  have hLinear (x : ℝ) : iteratedDeriv l G x = ∑ i, D i x :=
    iteratedDeriv_fun_sum fun i _ => ((hF i).of_le (by simp)).contDiffAt
  have hDiagonal : (fun x => (iteratedDeriv l G x)^2) = fun x => ∑ i, (D i x)^2 := by
    funext x
    rw [hLinear, pow_two, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [pow_two]
    refine Finset.sum_eq_single_of_mem i hi fun j _ hji => ?_
    by_cases hx : x ∈ Ioo (a i) (b i)
    · have hxj : x ∉ Ioo (a j) (b j) := fun hj => Set.disjoint_left.mp (hp i j hji.symm) hx hj
      rw [hZero j hxj, mul_zero]
    · rw [hZero i hx, zero_mul]
  have hSquareSupport (i : ι) : support (fun x => (D i x)^2) ⊆ Ioo (a i) (b i) := by
    intro x hx
    by_contra hn
    exact hx (by simp [hZero i hn])
  have hContinuous (i : ι) : Continuous (fun x => (D i x)^2) :=
    ((hF i).continuous_iteratedDeriv l (by simp)).pow 2
  have hInt (i : ι) : Integrable (fun x => (D i x)^2) :=
    (hContinuous i).integrable_of_hasCompactSupport
      (isCompact_Icc.of_isClosed_subset (isClosed_tsupport _)
        (closure_minimal ((hSquareSupport i).trans Ioo_subset_Icc_self) isClosed_Icc))
  have hIntegral (i : ι) : (∫ x, (D i x)^2) ≤ w * A^2 * q i := by
    have hBound (x : ℝ) : (D i x)^2 ≤ A^2 * q i := by
      simpa only [D, sq_abs, mul_pow, Real.sq_sqrt (hq i)] using
        pow_le_pow_left₀ (abs_nonneg _) (h i x) 2
    calc
      _ = ∫ x in a i..b i, (D i x)^2 :=
        (intervalIntegral.integral_eq_integral_of_support_subset
          ((hSquareSupport i).trans Ioo_subset_Ioc_self)).symm
      _ ≤ ∫ _ in a i..b i, A^2 * q i := intervalIntegral.integral_mono_on (hw i).1.le
        ((hContinuous i).intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _)
        (fun x _ => hBound x)
      _ = (b i - a i) * (A^2 * q i) := by rw [intervalIntegral.integral_const, smul_eq_mul]
      _ ≤ w * (A^2 * q i) := mul_le_mul_of_nonneg_right (hw i).2 (mul_nonneg (sq_nonneg _) (hq i))
      _ = w * A^2 * q i := (mul_assoc _ _ _).symm
  rw [hDiagonal]
  refine ⟨integrable_finsetSum Finset.univ fun i _ => hInt i, ?_⟩
  rw [integral_finsetSum Finset.univ (fun i _ => hInt i), Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => hIntegral i

end QG.Scalar.Measurements.Stations
