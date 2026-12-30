import QG.Scalar.Fields.Flight.Optics.FlightIncidentCoordinates
import QG.Scalar.Fields.Flight.Optics.FlightIncidentL1
import QG.Scalar.Measurements.NullFaces.Flux.FaceEnergy

/-! Summation of the modal incident Taylor estimates in the canonical half norm. -/

noncomputable section

open MeasureTheory Set QG.ScalarModel.Null
open QG.Scalar.Measurements.Stations (stationFlatDomain)
open scoped ContDiff

namespace QG.Scalar.Fields

set_option autoImplicit false

open private stationFlatModeData from QG.Scalar.Measurements.Stations.QuantumFields.StationFlatCoordinates
open private summable_inverse_degree_four from QG.Scalar.Measurements.NullFaces.Flux.FaceEnergy

/-- The real incident pairing decays to fifth order on the kernel of
the finite moment coordinates, with a whole-domain bound at scale one. -/
theorem flight_incident_sum {B : ℝ} (hB : 0 < B) :
    ∃ K ≥ (0:ℝ), ∀ n : ℕ, 0 < n →
      ∃ (ι : Type) (_ : Fintype ι) (M : stationFlatDomain B →ₗ[ℝ] (ι → ℝ)),
        Fintype.card ι ≤ 36 * n^3 ∧
        ∀ F, (n = 1 ∨ M F = 0) → ∀ (Z : ModeIndex → ℝ → ℝ) (C : ℝ), 0 ≤ C →
          (∀ j s, s ∈ Icc 0 B → ContDiffAt ℝ 5 (Z j) s ∧
            |Z j s| ≤ C / ((j.degree:ℝ)+1)^9 ∧
            |iteratedDeriv 5 (Z j) s| ≤ C / ((j.degree:ℝ)+1)^9) →
          |∑' j, ∫ s in (0:ℝ)..B, F.val j s * Z j s| ≤
            K * C / (n:ℝ)^5 * halfNorm F.val := by
  let d (j : ModeIndex) := (j.degree : ℝ) + 1
  let weight (j : ModeIndex) := (d j ^ 4)⁻¹
  let D : ℝ := max 1 (B^5)
  have hd (j : ModeIndex) : 1 ≤ d j := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hdPos (j : ModeIndex) : 0 < d j := zero_lt_one.trans_le (hd j)
  have hWeight : Summable weight := summable_inverse_degree_four
  have hWeightNonneg (j : ModeIndex) : 0 ≤ weight j := inv_nonneg.mpr (pow_nonneg (hdPos j).le _)
  have hD : 1 ≤ D := le_max_left _ _
  let K := (2 * B) * D * ∑' j, weight j
  refine ⟨K, mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hB.le)
    (zero_le_one.trans hD)) (tsum_nonneg hWeightNonneg), ?_⟩
  intro n hn
  obtain ⟨ι, hι, M, hCard, hTaylor⟩ := flight_incident_coordinates hB hn
  refine ⟨ι, hι, M, hCard, ?_⟩
  intro F hKernel Z C hC hZ
  have hnPos : 0 < (n : ℝ) := by exact_mod_cast hn
  let A := D * C / (n : ℝ)^5
  have hA : 0 ≤ A := div_nonneg (mul_nonneg (zero_le_one.trans hD) hC) (pow_nonneg hnPos.le _)
  let term (j : ModeIndex) := ∫ s in (0:ℝ)..B, F.val j s * Z j s
  have hPoint (j : ModeIndex) : ‖term j‖ ≤ (A * ((2 * B) * halfNorm F.val)) * weight j := by
    let mass := ∫ s : ℝ, ‖F.val j s‖
    have hMassNonneg : 0 ≤ mass := integral_nonneg fun _ => norm_nonneg _
    have hSplit : C / d j ^ 9 = C / d j ^ 5 * weight j := by
      dsimp only [weight]
      rw [← div_eq_mul_inv, div_div, ← pow_add]
    have hZDiff (s : ℝ) (hs : s ∈ Icc 0 B) : ContDiffAt ℝ 5 (Z j) s := (hZ j s hs).1
    have hModal : |term j| ≤ (A * weight j) * mass := by
      by_cases hDirect : n = 1 ∨ n ≤ j.degree
      · have hf : Continuous (F.val j) := (stationFlatModeData F j).1.continuous
        have hZCont : ContinuousOn (Z j) (Icc 0 B) :=
          fun s hs => (hZDiff s hs).continuousAt.continuousWithinAt
        have hInt : IntervalIntegrable (fun s => |F.val j s * Z j s|) volume 0 B :=
          (hf.continuousOn.mul hZCont).abs.intervalIntegrable_of_Icc hB.le
        have hMass : (∫ s in (0:ℝ)..B, ‖F.val j s‖) = mass := by
          rw [intervalIntegral.integral_of_le hB.le]
          refine setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs => ?_
          rw [(stationFlatModeData F j).2.2 s (fun h => hs (Ioo_subset_Ioc_self h)), norm_zero]
        have hDirectInt : |term j| ≤ (C / d j ^ 9) * mass := by
          rw [← hMass, ← intervalIntegral.integral_const_mul]
          refine (intervalIntegral.abs_integral_le_integral_abs hB.le).trans
            (intervalIntegral.integral_mono_on hB.le hInt
              ((continuous_const.mul hf.norm).intervalIntegrable 0 B) ?_)
          intro s hs
          rw [abs_mul, Real.norm_eq_abs, mul_comm (C / d j ^ 9)]
          exact mul_le_mul_of_nonneg_left (hZ j s hs).2.1 (abs_nonneg _)
        have hnd : (n : ℝ) ≤ d j := by
          rcases hDirect with hnOne | hj
          · simpa only [hnOne, Nat.cast_one] using hd j
          · exact (Nat.cast_le.mpr hj).trans (le_add_of_nonneg_right zero_le_one)
        have hRatio : C / d j ^ 5 ≤ A := calc
          _ ≤ C / (n : ℝ)^5 := div_le_div_of_nonneg_left hC (pow_pos hnPos _)
            (pow_le_pow_left₀ hnPos.le hnd _)
          _ ≤ A := div_le_div_of_nonneg_right (le_mul_of_one_le_left hC hD) (pow_nonneg hnPos.le _)
        refine hDirectInt.trans (mul_le_mul_of_nonneg_right ?_ hMassNonneg)
        rw [hSplit]
        exact mul_le_mul_of_nonneg_right hRatio (hWeightNonneg j)
      · have hMF : M F = 0 := hKernel.resolve_left fun h => hDirect (Or.inl h)
        have hj : j.degree < n := lt_of_not_ge fun h => hDirect (Or.inr h)
        have hTaylorInt := hTaylor F hMF j hj (Z j) (C / d j ^ 9)
          (div_nonneg hC (pow_nonneg (hdPos j).le _)) hZDiff (fun s hs => (hZ j s hs).2.2)
        refine hTaylorInt.trans (mul_le_mul_of_nonneg_right ?_ hMassNonneg)
        rw [hSplit, div_pow, mul_right_comm (C / d j ^ 5)]
        apply mul_le_mul_of_nonneg_right _ (hWeightNonneg j)
        unfold A
        rw [← mul_div_assoc]
        apply div_le_div_of_nonneg_right _ (pow_nonneg hnPos.le _)
        calc
          _ ≤ C * B^5 := mul_le_mul_of_nonneg_right (div_le_self hC (one_le_pow₀ (hd j)))
            (pow_nonneg hB.le _)
          _ ≤ C * D := mul_le_mul_of_nonneg_left (le_max_right _ _) hC
          _ = D * C := mul_comm _ _
    rw [Real.norm_eq_abs]
    calc
      _ ≤ (A * weight j) * mass := hModal
      _ ≤ (A * weight j) * ((2 * B) * halfNorm F.val) :=
        mul_le_mul_of_nonneg_left (flight_incident_l1 hB F j) (mul_nonneg hA (hWeightNonneg j))
      _ = _ := mul_right_comm _ _ _
  have hMajorant := hWeight.mul_left (A * ((2 * B) * halfNorm F.val))
  have hSum := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hPoint hMajorant
  change |∑' j, term j| ≤ K * C / (n : ℝ)^5 * halfNorm F.val
  rw [← Real.norm_eq_abs]
  calc
    _ ≤ ∑' j, ‖term j‖ := norm_tsum_le_tsum_norm hSum
    _ ≤ ∑' j, (A * ((2 * B) * halfNorm F.val)) * weight j := hSum.tsum_le_tsum hPoint hMajorant
    _ = _ := by
      rw [tsum_mul_left]
      dsimp only [A, K]
      ring

end QG.Scalar.Fields
