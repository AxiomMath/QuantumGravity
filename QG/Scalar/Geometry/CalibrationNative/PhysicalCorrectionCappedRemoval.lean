import QG.Scalar.Geometry.CalibrationNative.PhysicalCorrectionRemovalPrice
import QG.Scalar.Geometry.CalibrationNative.PhysicalCorrectionSeed

/-! The bounded additional label on the physical removed-sector carrier. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace

namespace QG.Scalar.Geometry.PhysicalCorrectionCappedRemoval
open ScalarModel ScalarModel.BH Boson Boson.Removal Recognition QG.Spectral QG.Scalar.Fields
open NativeCountPair PhysicalEnergyWindow PhysicalCorrectionRemovalPrice PhysicalCorrectionSeed

abbrev RemovalFibre (n : ℕ) : Type := Lp ℂ 2 ((dm 1).prod (dm n))
abbrev RemovalSpace : Type := lp RemovalFibre 2

variable {H : Hilbert}

/-- On each physical momentum-spin shell, the extra removal has its exact
square-root weight on the removed momentum. -/
def weightedWave (S : Sectors H) (w : Space3 → ℝ) (v : H.E) (n : ℕ)
    (p : Modes 1 × Modes n) : ℂ :=
  (Real.sqrt (w (p.1.1 0)) : ℂ) * Removal.raw (S.wave (1+n) v) p.1 p.2

private theorem weightedWave_memLp (S : Sectors H) {w : Space3 → ℝ} (hw : Measurable w)
    {W : ℝ} (hW : ∀ k, w k ≤ W) (v : H.E) (n : ℕ) :
    MemLp (weightedWave S w v n) 2 ((dm 1).prod (dm n)) := by
  have hRaw : MemLp (fun p : Modes 1 × Modes n => Removal.raw (S.wave (1+n) v) p.1 p.2) 2
      ((dm 1).prod (dm n)) :=
    (((sector_memLp (S.valid (1+n) v)).comp_measurePreserving (join_preserving 1 n)).const_mul _)
  have hWeight : Measurable (fun p : Modes 1 × Modes n => (Real.sqrt (w (p.1.1 0)) : ℂ)) := by
    exact (Real.continuous_sqrt.measurable.comp
      (hw.comp ((measurable_pi_apply 0).comp (measurable_fst.comp measurable_fst)))).complex_ofReal
  refine hRaw.of_le_mul (c := Real.sqrt W) (hWeight.aestronglyMeasurable.mul hRaw.aestronglyMeasurable)
    (Eventually.of_forall fun p => ?_)
  rw [weightedWave, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hW _)) (norm_nonneg _)

private theorem norm_sq_of_toLp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℂ} (hf : MemLp f 2 μ) :
    ENNReal.ofReal (‖hf.toLp f‖ ^ 2) = ∫⁻ p, ENNReal.ofReal (‖f p‖ ^ 2) ∂μ := by
  have hnorm : ‖hf.toLp f‖ ^ 2 = ∫ p, ‖f p‖ ^ 2 ∂μ := by
    rw [Lp.norm_toLp, toReal_eLpNorm, lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num)
      hf.aestronglyMeasurable, ENNReal.toReal_ofNat]
    simp only [Real.rpow_two, show (2 : ℝ)⁻¹ = 1/2 by norm_num, ← Real.sqrt_eq_rpow]
    exact Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)
  rw [hnorm, ofReal_integral_eq_lintegral_ofReal (hf.integrable_norm_pow (by decide))
    (.of_forall fun _ => sq_nonneg _)]

private theorem weightedWave_norm_sq (S : Sectors H) {w : Space3 → ℝ}
    (hw₀ : ∀ k, 0 ≤ w k) (v : H.E) (n : ℕ)
    (h : MemLp (weightedWave S w v n) 2 ((dm 1).prod (dm n))) :
    ENNReal.ofReal (‖h.toLp (weightedWave S w v n)‖ ^ 2) = weightedRemovalMass S w 0 v n := by
  rw [norm_sq_of_toLp h, weightedRemovalMass]
  simp only [pow_zero, one_pow, ENNReal.ofReal_one, one_mul]
  apply lintegral_congr
  intro p
  rw [weightedWave, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt (hw₀ _), ENNReal.ofReal_mul (hw₀ _)]

/-- The exact physical one-label removal on the sharp active-energy cap.
The ordinary bounded map has norm at most the square root of the cap. -/
theorem cappedWeightedRemoval_exists (S : Sectors H) {w : Space3 → ℝ} (hw : Measurable w)
    (hw₀ : ∀ k, 0 ≤ w k) {W : ℝ} (hW : ∀ k, w k ≤ W) {cap : ℝ} (hc : 0 ≤ cap) :
    let E := (sharpAdditiveObservable w hw).spectral S
    ∃ B : H.E →L[ℂ] RemovalSpace, ‖B‖ ≤ Real.sqrt cap ∧ ∀ v n,
      (B v n : Modes 1 × Modes n → ℂ) =ᵐ[(dm 1).prod (dm n)]
        weightedWave S w (E.P (Iic cap) v) n := by
  intro E
  let Q := E.P (Iic cap)
  let hRow (v : H.E) (n : ℕ) := weightedWave_memLp S hw hW (Q v) n
  let row (v : H.E) (n : ℕ) : RemovalFibre n := (hRow v n).toLp (weightedWave S w (Q v) n)
  have hRowAE (v : H.E) (n : ℕ) : (row v n : Modes 1 × Modes n → ℂ) =ᵐ[(dm 1).prod (dm n)]
      weightedWave S w (Q v) n := (hRow v n).coeFn_toLp
  have hSum (v : H.E) : (∑' n, ENNReal.ofReal (‖row v n‖ ^ 2)) ≤ ENNReal.ofReal (cap * ‖v‖^2) := by
    rw [ENNReal.ofReal_mul hc]
    simp_rw [show ∀ n, ENNReal.ofReal (‖row v n‖ ^ 2) = weightedRemovalMass S w 0 (Q v) n from
      fun n => weightedWave_norm_sq S hw₀ (Q v) n (hRow v n)]
    exact weighted_removal_active_cap S hw hw₀ cap v
  have hMem (v : H.E) : Memℓp (row v) 2 := by
    apply memℓp_gen' (C := cap * ‖v‖^2)
    intro terms
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hc (sq_nonneg _))).mp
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
  have hBound (v : H.E) : ‖B₀ v‖ ≤ Real.sqrt cap * ‖v‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    change ‖b v‖^2 ≤ (Real.sqrt cap * ‖v‖)^2
    rw [mul_pow, Real.sq_sqrt hc]
    apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hc (sq_nonneg _))).mp
    have hNorm : ‖b v‖^2 = ∑' n, ‖row v n‖^2 := by
      simpa only [← Real.rpow_natCast, Nat.cast_ofNat, ENNReal.toReal_ofNat] using
        (lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (b v))
    have hSummable := ((hMem v).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal))
    rw [hNorm, ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) (by simpa using hSummable)]
    exact hSum v
  exact ⟨B₀.mkContinuous (Real.sqrt cap) hBound,
    B₀.mkContinuous_norm_le (Real.sqrt_nonneg _) hBound, hRowAE⟩

end QG.Scalar.Geometry.PhysicalCorrectionCappedRemoval
