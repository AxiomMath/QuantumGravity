import QG.Scalar.Geometry.CalibrationNative.PhysicalCorrectionWeightedLabel
import QG.Scalar.Geometry.CalibrationNative.PhysicalCorrectionSpectatorNumber

/-! Weighted uncut removal as a bounded map from physical number-graph coordinates. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace

namespace QG.Scalar.Geometry.PhysicalCorrectionUncutRemoval
open ScalarModel ScalarModel.BH Boson Boson.Removal Recognition QG.Spectral QG.Scalar.Fields
open NativeCountPair PhysicalEnergyWindow PhysicalCorrectionRemovalPrice PhysicalCorrectionCappedRemoval
open private number_nonnegative from QG.Scalar.Geometry.CalibrationNative.PhysicalNumberWindow
open private weightedWave_memLp weightedWave_norm_sq from QG.Scalar.Geometry.CalibrationNative.PhysicalCorrectionCappedRemoval

variable {H : Hilbert}

/-- Inverse of the first number graph followed by the actual weighted removal. -/
theorem uncutWeightedRemoval_exists (S : Sectors H) (h : ℝ) {w : Space3 → ℝ} (hw : Measurable w)
    (hw₀ : ∀ k, 0 ≤ w k) {W : ℝ} (hW : 0 ≤ W) (hwW : ∀ k, w k ≤ W) :
    let Q := graphInverse (S.fock h).number 1
    ∃ R : H.E →L[ℂ] RemovalSpace, ‖R‖ ≤ Real.sqrt W ∧ ∀ v n,
      (R v n : Modes 1 × Modes n → ℂ) =ᵐ[(dm 1).prod (dm n)] weightedWave S w (Q v) n := by
  intro Q
  have hQ (v : H.E) : Graph ((S.fock h).number.power (1 : ℕ)) (Q v) v :=
    (graphInverse_iff (number_nonnegative (S.fock h)) 1 _ _).mpr rfl
  let hRow (v : H.E) (n : ℕ) := weightedWave_memLp S hw hwW (Q v) n
  let row (v : H.E) (n : ℕ) : RemovalFibre n := (hRow v n).toLp (weightedWave S w (Q v) n)
  have hRowAE (v : H.E) (n : ℕ) : (row v n : Modes 1 × Modes n → ℂ) =ᵐ[(dm 1).prod (dm n)]
      weightedWave S w (Q v) n := (hRow v n).coeFn_toLp
  have hSum (v : H.E) : (∑' n, ENNReal.ofReal (‖row v n‖ ^ 2)) ≤ ENNReal.ofReal (W * ‖v‖^2) := by
    rw [ENNReal.ofReal_mul hW]
    simp_rw [show ∀ n, ENNReal.ofReal (‖row v n‖ ^ 2) = weightedRemovalMass S w 0 (Q v) n from
      fun n => weightedWave_norm_sq S hw₀ (Q v) n (hRow v n)]
    simpa only [zero_add, Nat.cast_one] using weighted_removal_number_graph S (hbar := h) hw hW hw₀ hwW 0 (hQ v)
  have hMem (v : H.E) : Memℓp (row v) 2 := by
    apply memℓp_gen' (C := W * ‖v‖^2)
    intro terms
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hW (sq_nonneg _))).mp
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
    exact (ENNReal.sum_le_tsum _).trans (hSum v)
  let b (v : H.E) : RemovalSpace := ⟨row v, hMem v⟩
  let B₀ : H.E →ₗ[ℂ] RemovalSpace :=
    { toFun := b
      map_add' := by
        intro u v
        apply lp.ext
        funext n
        change row (u+v) n = row u n + row v n
        apply Lp.ext
        have hwave := (S.wave_add (1+n) (Q u) (Q v))
        rw [← map_add Q] at hwave
        filter_upwards [hRowAE (u+v) n, hRowAE u n, hRowAE v n,
          Lp.coeFn_add (row u n) (row v n), ae_join (d := 1) (n := n) hwave]
          with p hp hu hv hAdd hWave
        rw [hp, hAdd]
        simp only [Pi.add_apply, hu, hv, weightedWave, Removal.raw, hWave, mul_add]
      map_smul' := by
        intro a v
        apply lp.ext
        funext n
        change row (a • v) n = a • row v n
        apply Lp.ext
        have hwave := S.wave_smul (1+n) a (Q v)
        rw [← map_smul Q] at hwave
        filter_upwards [hRowAE (a • v) n, hRowAE v n, Lp.coeFn_smul a (row v n),
          ae_join (d := 1) (n := n) hwave] with p hp hv hSmul hWave
        rw [hp, hSmul]
        simp only [Pi.smul_apply, hv, weightedWave, Removal.raw, hWave, smul_eq_mul]
        ring }
  have hBound (v : H.E) : ‖B₀ v‖ ≤ Real.sqrt W * ‖v‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    change ‖b v‖^2 ≤ (Real.sqrt W * ‖v‖)^2
    rw [mul_pow, Real.sq_sqrt hW]
    apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hW (sq_nonneg _))).mp
    have hNorm : ‖b v‖^2 = ∑' n, ‖row v n‖^2 := by
      simpa only [← Real.rpow_natCast, Nat.cast_ofNat, ENNReal.toReal_ofNat] using
        (lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (b v))
    have hSummable := ((hMem v).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal))
    rw [hNorm, ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) (by simpa using hSummable)]
    exact hSum v
  exact ⟨B₀.mkContinuous (Real.sqrt W) hBound,
    B₀.mkContinuous_norm_le (Real.sqrt_nonneg _) hBound, hRowAE⟩

end QG.Scalar.Geometry.PhysicalCorrectionUncutRemoval
