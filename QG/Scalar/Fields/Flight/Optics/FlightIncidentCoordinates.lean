import Mathlib.Analysis.Calculus.Taylor
import QG.Scalar.Measurements.Stations.QuantumFields.StationFlatCoordinates

/-! Piecewise Taylor moments on the finite smooth incident domain. -/

noncomputable section

open MeasureTheory Set QG.ScalarModel.Null
open QG.Scalar.Records (degreeLines mem_degreeLines)
open QG.Scalar.Measurements.Stations (stationFlatDomain)
open scoped BigOperators ContDiff

namespace QG.Scalar.Fields

set_option autoImplicit false

open private stationFlatModeData from QG.Scalar.Measurements.Stations.QuantumFields.StationFlatCoordinates
open private degreeLines_card_le from QG.Scalar.Measurements.Area.Synthesis.SlotFamilyGeometry

private def incidentCellMoment {B : ℝ} (a b : ℝ) (j : ModeIndex) (k : ℕ) :
    stationFlatDomain B →ₗ[ℝ] ℝ := by
  have hInt (F : stationFlatDomain B) :
      IntervalIntegrable (fun s => F.val j s * (s - a)^k) volume a b :=
    ((stationFlatModeData F j).1.continuous.mul ((continuous_id.sub continuous_const).pow k)).intervalIntegrable
      a b
  exact {
    toFun F := ∫ s in a..b, F.val j s * (s - a)^k
    map_add' F G := by
      change (∫ s in a..b, (F.val j s + G.val j s) * (s - a)^k) = _
      simp only [add_mul]
      exact intervalIntegral.integral_add (hInt F) (hInt G)
    map_smul' d F := by
      change (∫ s in a..b, (d * F.val j s) * (s - a)^k) = _
      simp_rw [mul_assoc, intervalIntegral.integral_const_mul]
      rfl }

private theorem incidentCellEstimate {a b C : ℝ} (hab : a < b) (hC : 0 ≤ C)
    {f Z : ℝ → ℝ} (hf : Continuous f)
    (hZ : ∀ s ∈ Icc a b, ContDiffAt ℝ 5 Z s)
    (hDeriv : ∀ s ∈ Icc a b, |iteratedDeriv 5 Z s| ≤ C)
    (hMoments : ∀ k : ℕ, k < 5 → (∫ s in a..b, f s * (s - a)^k) = 0) :
    |∫ s in a..b, f s * Z s| ≤ C * (b - a)^5 * ∫ s in a..b, ‖f s‖ := by
  let c (k : ℕ) : ℝ := (k.factorial : ℝ)⁻¹ * iteratedDerivWithin k Z (Icc a b) a
  let P (s : ℝ) := ∑ k ∈ Finset.range 5, c k * (s - a)^k
  have hP : Continuous P :=
    continuous_finsetSum _ fun k _ => continuous_const.mul ((continuous_id.sub continuous_const).pow k)
  have hTaylor (s : ℝ) : taylorWithinEval Z 4 (Icc a b) a s = P s := by
    rw [taylor_within_apply]
    apply Finset.sum_congr rfl
    intro k _
    simp only [c, smul_eq_mul]
    ring
  have hZOn : ContDiffOn ℝ (4 + 1) Z (Icc a b) := fun s hs => (hZ s hs).contDiffWithinAt
  have hWithin (s : ℝ) (hs : s ∈ Icc a b) :
      ‖iteratedDerivWithin 5 Z (Icc a b) s‖ ≤ C := by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hab) (hZ s hs) hs, Real.norm_eq_abs]
    exact hDeriv s hs
  have hRem (s : ℝ) (hs : s ∈ Icc a b) : |Z s - P s| ≤ C * (b - a)^5 := by
    have hs₀ : 0 ≤ s - a := sub_nonneg.mpr hs.1
    have hBound := taylor_mean_remainder_bound (n := 4) hab.le hZOn hs hWithin
    rw [hTaylor, Real.norm_eq_abs] at hBound
    exact hBound.trans ((div_le_self (mul_nonneg hC (pow_nonneg hs₀ _)) (by norm_num)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs₀ (sub_le_sub_right hs.2 a) _) hC))
  have hCancel : (∫ s in a..b, f s * P s) = 0 := by
    have hTerm (s : ℝ) : f s * P s = ∑ k ∈ Finset.range 5, c k * (f s * (s - a)^k) := by
      simp only [P, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      ring
    simp_rw [hTerm]
    have hInt (k : ℕ) : IntervalIntegrable (fun s => c k * (f s * (s - a)^k)) volume a b :=
      (continuous_const.mul (hf.mul ((continuous_id.sub continuous_const).pow k))).intervalIntegrable a b
    rw [intervalIntegral.integral_finsetSum (fun k _ => hInt k)]
    apply Finset.sum_eq_zero
    intro k hk
    rw [intervalIntegral.integral_const_mul, hMoments k (Finset.mem_range.mp hk), mul_zero]
  have hZCont := hZOn.continuousOn
  have hFZ : IntervalIntegrable (fun s => f s * Z s) volume a b :=
    (hf.continuousOn.mul hZCont).intervalIntegrable_of_Icc hab.le
  have hFP : IntervalIntegrable (fun s => f s * P s) volume a b := (hf.mul hP).intervalIntegrable a b
  have hSub : (∫ s in a..b, f s * (Z s - P s)) = ∫ s in a..b, f s * Z s := by
    simp_rw [mul_sub]
    rw [intervalIntegral.integral_sub hFZ hFP, hCancel, sub_zero]
  have hRemInt : IntervalIntegrable (fun s => |f s * (Z s - P s)|) volume a b :=
    (hf.continuousOn.mul (hZCont.sub hP.continuousOn)).abs.intervalIntegrable_of_Icc hab.le
  rw [← hSub, ← intervalIntegral.integral_const_mul]
  refine (intervalIntegral.abs_integral_le_integral_abs hab.le).trans
    (intervalIntegral.integral_mono_on hab.le hRemInt
      ((continuous_const.mul hf.norm).intervalIntegrable a b) ?_)
  intro s hs
  rw [abs_mul, Real.norm_eq_abs, mul_comm (C * (b - a)^5)]
  exact mul_le_mul_of_nonneg_left (hRem s hs) (abs_nonneg _)

/-- Five centered moments on each radial cell control smooth tests
against every retained angular mode. -/
theorem flight_incident_coordinates {B : ℝ} (hB : 0 < B) {N : ℕ} (hN : 0 < N) :
    ∃ (ι : Type) (_ : Fintype ι) (M : stationFlatDomain B →ₗ[ℝ] (ι → ℝ)),
      Fintype.card ι ≤ 36 * N^3 ∧
      ∀ F, M F = 0 → ∀ j : ModeIndex, j.degree < N →
        ∀ (Z : ℝ → ℝ) (C : ℝ), 0 ≤ C →
          (∀ s ∈ Icc 0 B, ContDiffAt ℝ 5 Z s) →
          (∀ s ∈ Icc 0 B, |iteratedDeriv 5 Z s| ≤ C) →
          |∫ s in (0:ℝ)..B, F.val j s * Z s| ≤
            C * (B / (N:ℝ))^5 * ∫ s : ℝ, ‖F.val j s‖ := by
  let δ := B / (N : ℝ)
  let edge (i : ℕ) := (i : ℝ) * δ
  let ι := ↥(degreeLines (N - 1)) × Fin N × Fin 5
  let M : stationFlatDomain B →ₗ[ℝ] (ι → ℝ) :=
    LinearMap.pi fun p : ι =>
      incidentCellMoment (edge p.2.1.val) (edge (p.2.1.val + 1)) p.1.val p.2.2.val
  refine ⟨ι, inferInstance, M, ?_, ?_⟩
  · change Fintype.card (↥(degreeLines (N - 1)) × Fin N × Fin 5) ≤ 36 * N^3
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, Fintype.card_fin]
    calc
      _ ≤ (3 * ((N - 1) + 1) * (2 * (N - 1) + 1)) * (N * 5) :=
        Nat.mul_le_mul_right _ (degreeLines_card_le (N - 1))
      _ ≤ (3 * N * (2 * N)) * (N * 5) := by
        rw [show N - 1 + 1 = N by omega]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left (3 * N) (by omega))
      _ = 30 * N^3 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by decide)
  · intro F hF j hj Z C hC hZ hDeriv
    have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
    have hδ : 0 < δ := div_pos hB hN'
    have hZero : edge 0 = 0 := by simp [edge]
    have hEnd : edge N = B := by
      change (N : ℝ) * (B / (N : ℝ)) = B
      rw [mul_comm, div_mul_cancel₀ _ hN'.ne']
    have hStep (i : ℕ) : edge (i + 1) - edge i = δ := by
      simp only [edge, Nat.cast_add, Nat.cast_one]
      ring
    have hLt (i : ℕ) : edge i < edge (i + 1) :=
      sub_pos.mp ((hStep i).symm ▸ hδ)
    have hInterval (i : ℕ) (hi : i < N) : Icc (edge i) (edge (i + 1)) ⊆ Icc 0 B := by
      apply Icc_subset_Icc (by dsimp [edge]; positivity)
      rw [← hEnd]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hi) hδ.le
    let f := F.val j
    have hf : Continuous f := (stationFlatModeData F j).1.continuous
    have hMoments (i : ℕ) (hi : i < N) (k : ℕ) (hk : k < 5) :
        (∫ s in edge i..edge (i + 1), f s * (s - edge i)^k) = 0 := by
      let p : ι := (⟨j, (mem_degreeLines _ _).mpr (by omega)⟩, ⟨i, hi⟩, ⟨k, hk⟩)
      exact congrFun hF p
    have hCell (i : ℕ) (hi : i < N) :
        |∫ s in edge i..edge (i + 1), f s * Z s| ≤
          C * δ^5 * ∫ s in edge i..edge (i + 1), ‖f s‖ := by
      rw [← hStep i]
      exact incidentCellEstimate (hLt i) hC hf (fun s hs => hZ s (hInterval i hi hs))
        (fun s hs => hDeriv s (hInterval i hi hs)) (hMoments i hi)
    have hZCont : ContinuousOn Z (Icc 0 B) :=
      fun s hs => (hZ s hs).continuousAt.continuousWithinAt
    have hSumZ := intervalIntegral.sum_integral_adjacent_intervals (a := edge) (n := N)
      (f := fun s => f s * Z s) (μ := volume) fun i hi =>
        (hf.continuousOn.mul (hZCont.mono (hInterval i hi))).intervalIntegrable_of_Icc (hLt i).le
    have hSumNorm := intervalIntegral.sum_integral_adjacent_intervals (a := edge) (n := N)
      (f := fun s => ‖f s‖) (μ := volume) fun i _ => hf.norm.intervalIntegrable _ _
    rw [hZero, hEnd] at hSumZ hSumNorm
    have hMass : (∫ s in (0:ℝ)..B, ‖f s‖) = ∫ s : ℝ, ‖f s‖ := by
      rw [intervalIntegral.integral_of_le hB.le]
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs => ?_
      rw [show f s = 0 from (stationFlatModeData F j).2.2 s
        (fun h => hs (Ioo_subset_Ioc_self h)), norm_zero]
    calc
      |∫ s in (0:ℝ)..B, f s * Z s| =
          |∑ i ∈ Finset.range N, ∫ s in edge i..edge (i + 1), f s * Z s| :=
        congrArg abs hSumZ.symm
      _ ≤ ∑ i ∈ Finset.range N, |∫ s in edge i..edge (i + 1), f s * Z s| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.range N, C * δ^5 * ∫ s in edge i..edge (i + 1), ‖f s‖ :=
        Finset.sum_le_sum fun i hi => hCell i (Finset.mem_range.mp hi)
      _ = C * δ^5 * ∫ s : ℝ, ‖f s‖ := by rw [← Finset.mul_sum, hSumNorm, hMass]

end QG.Scalar.Fields
