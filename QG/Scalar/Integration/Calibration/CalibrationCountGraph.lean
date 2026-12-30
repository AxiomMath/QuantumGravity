import QG.Scalar.Integration.Calibration.CalibrationStaticGraph
import QG.Scalar.Integration.Calibration.CalibrationOccupationScaling

/-! Occupation truncation of the relative static energy form on the original density. -/

noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace ENNReal

namespace QG.Scalar.Integration

open ScalarModel Boson Recognition Witness QG.Scalar.Geometry.PriorGaussian
open private densityColumns densityColumns_norm
  staticCalibrationMean_eq_pulledGraph_lp from QG.Scalar.Integration.Calibration.CalibrationStaticGraph

variable {H : Hilbert} {ħ : ℝ}

private theorem columnNormSq (v : lp (fun _ : ℕ => H.E) 2) :
    ‖v‖ ^ 2 = ∑' j, ‖v j‖ ^ 2 := by
  simpa using lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) v

private theorem columnSquareSummable (v : lp (fun _ : ℕ => H.E) 2) :
    Summable (fun j => ‖v j‖ ^ 2) := by
  simpa using (lp.memℓp v).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)

/-- Apply the ordinary count projection before either static reading. -/
def calibrationCountColumns (F : Fock H ħ) {D : Set ℝ} (hD : MeasurableSet D)
    (v : lp (fun _ : ℕ => H.E) 2) : lp (fun _ : ℕ => H.E) 2 :=
  ⟨fun j => F.number.P D (v j), memℓp_gen (by
    have hs := Summable.of_nonneg_of_le (fun j => sq_nonneg ‖F.number.P D (v j)‖)
      (fun j => pow_le_pow_left₀ (norm_nonneg _) ((fromSpectral F.number).contract hD (v j)) 2)
      (columnSquareSummable v)
    simpa using hs)⟩

/-- The projected square-summed norm is exactly the normal-state occupation mass. -/
private theorem calibrationCountColumns_mass (F : Fock H ħ) (ρ : State H)
    {D : Set ℝ} (hD : MeasurableSet D) :
    ‖calibrationCountColumns F hD (densityColumns ρ)‖ ^ 2 = (stateLaw ρ F.number).real D := by
  rw [columnNormSq, measureReal_def, stateLaw, Measure.sum_apply _ hD]
  have hm (j : ℕ) : F.number.law (ρ.vec j) D = ENNReal.ofReal (‖F.number.P D (ρ.vec j)‖ ^ 2) := by
    let := F.number.finite (ρ.vec j)
    rw [← F.number.mass _ _ hD, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  let v := calibrationCountColumns F hD (densityColumns ρ)
  change (∑' j, ‖v j‖ ^ 2) = (∑' j, F.number.law (ρ.vec j) D).toReal
  simp_rw [hm]
  change (∑' j, ‖v j‖ ^ 2) = (∑' j, ENNReal.ofReal (‖v j‖ ^ 2)).toReal
  rw [← ENNReal.ofReal_tsum_of_nonneg (f := fun j => ‖v j‖ ^ 2) (fun _ => sq_nonneg _)
    (columnSquareSummable v), ENNReal.toReal_ofReal (tsum_nonneg fun _ => sq_nonneg _)]

private theorem countProjection_compl (F : Fock H ħ) {D : Set ℝ} (hD : MeasurableSet D)
    (v : H.E) : F.number.P D v + F.number.P Dᶜ v = v := by
  let S := F.number
  have hi : ind D + ind Dᶜ = (1 : ℝ → ℂ) := by
    funext t
    by_cases ht : t ∈ D <;> simp [ind, ht]
  have he : S.P D + S.P Dᶜ = 1 := by
    rw [← boundedInd S hD, ← boundedInd S hD.compl]
    apply operatorDiag
    intro u
    let := S.finite u
    rw [add_apply, inner_add_right, boundedDiag S (indBB hD), boundedDiag S (indBB hD.compl),
      ← integral_add (bbInt _ (indBB hD)) (bbInt _ (indBB hD.compl)), ← Pi.add_def, hi,
      ← boundedDiag S bbOne, boundedOne S u, one_apply_eq_self]
  simpa only [add_apply, one_apply_eq_self] using congrArg (fun T : Op H => T v) he

private theorem calibrationCountColumns_compl (F : Fock H ħ) {D : Set ℝ} (hD : MeasurableSet D)
    (v : lp (fun _ : ℕ => H.E) 2) :
    calibrationCountColumns F hD v + calibrationCountColumns F hD.compl v = v := by
  apply Subtype.ext
  funext j
  exact countProjection_compl F hD (v j)

private theorem calibrationCountColumns_pair (F : Fock H ħ) {D : Set ℝ} (hD : MeasurableSet D)
    (v z : lp (fun _ : ℕ => H.E) 2) :
    ⟪calibrationCountColumns F hD v, z⟫_ℂ = ⟪v, calibrationCountColumns F hD z⟫_ℂ := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  apply tsum_congr
  intro j
  change ⟪F.number.P D (v j), z j⟫_ℂ = ⟪v j, F.number.P D (z j)⟫_ℂ
  calc
    _ = ⟪v j, (F.number.P D).adjoint (z j)⟫_ℂ :=
      (ContinuousLinearMap.adjoint_inner_right _ _ _).symm
    _ = _ := by rw [ContinuousLinearMap.isSelfAdjoint_iff'.mp (F.number.symm D hD)]

/-- For the signed comparison, the fitted error is needed only below the
occupation cutoff. The exact difference of the untruncated graphs bounds
the high-count contribution, with the same density on both sides. -/
theorem staticCalibrationMean_relativeCountBound {c : Constants} {x : Realized c}
    (E : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (ρ : State x.H) (f b s : Amp) {R : ℝ} (hR : 0 ≤ R) (N : ℝ)
    (before after fitted : lp (fun _ : ℕ => x.H.E) 2)
    (hBefore : ∀ j, Graph x.F.energy.operator (calibrationReadFrame E S B f s (ρ.vec j))
      (calibrationReadFrame E S B f s (before j)))
    (hAfter : ∀ j, Graph x.F.energy.operator (calibrationReadFrame E S B (f + b) s (ρ.vec j))
      (calibrationReadFrame E S B (f + b) s (after j))) :
    |R * (staticCalibrationMean E S B ρ (f + b) s - staticCalibrationMean E S B ρ f s) -
      R * (∑' j, ⟪x.F.number.P (Iio N) (ρ.vec j), fitted j⟫_ℂ).re| ≤
      R * (‖calibrationCountColumns x.F (D := Iio N) measurableSet_Iio (after - before - fitted)‖ +
        √((stateLaw ρ x.F.number).real (Ici N)) * ‖after - before‖) := by
  let v := densityColumns ρ
  let d := after - before
  let hD : MeasurableSet (Iio N) := measurableSet_Iio
  let low := calibrationCountColumns x.F hD v
  let high := calibrationCountColumns x.F hD.compl v
  let err := calibrationCountColumns x.F hD (d - fitted)
  have hSplit : low + high = v := calibrationCountColumns_compl x.F hD v
  have hHigh : ‖high‖ = √((stateLaw ρ x.F.number).real (Ici N)) := by
    rw [← Real.sqrt_sq (norm_nonneg high)]
    congr 1
    exact (calibrationCountColumns_mass x.F ρ hD.compl).trans (by rw [compl_Iio])
  rw [staticCalibrationMean_eq_pulledGraph_lp E S B ρ f s before hBefore,
    staticCalibrationMean_eq_pulledGraph_lp E S B ρ (f + b) s after hAfter]
  change |R * ((⟪v, after⟫_ℂ).re - (⟪v, before⟫_ℂ).re) -
    R * (∑' j, ⟪low j, fitted j⟫_ℂ).re| ≤ R * (‖err‖ + _)
  rw [← lp.inner_eq_tsum, ← mul_sub, ← Complex.sub_re, ← inner_sub_right,
    abs_mul, abs_of_nonneg hR, ← Complex.sub_re]
  have hPair : ⟪v, d⟫_ℂ - ⟪low, fitted⟫_ℂ = ⟪v, err⟫_ℂ + ⟪high, d⟫_ℂ := by
    calc
      _ = ⟪low, d⟫_ℂ + ⟪high, d⟫_ℂ - ⟪low, fitted⟫_ℂ := by
        nth_rw 1 [← hSplit]
        rw [inner_add_left]
      _ = ⟪low, d - fitted⟫_ℂ + ⟪high, d⟫_ℂ := by
        have h : ⟪low, d - fitted⟫_ℂ = ⟪low, d⟫_ℂ - ⟪low, fitted⟫_ℂ := inner_sub_right ..
        rw [h]
        ring
      _ = _ := by rw [← calibrationCountColumns_pair x.F hD]

  change R * |(⟪v, d⟫_ℂ - ⟪low, fitted⟫_ℂ).re| ≤ _
  rw [hPair, Complex.add_re, ← hHigh]
  apply mul_le_mul_of_nonneg_left _ hR
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (Complex.abs_re_le_norm _).trans (by
      simpa only [v, densityColumns_norm, one_mul] using norm_inner_le_norm (𝕜 := ℂ) v err)
  · exact (Complex.abs_re_le_norm _).trans (norm_inner_le_norm (𝕜 := ℂ) high d)

/-- A finite-carrier occupation moment gives a real tail bound on the
same counting spectrum after positive physical dilation. -/
theorem installedCarrier_numberTail_real (F : Fock H ħ)
    (C : Submodule ℂ RealFrameAmbient) (κ : Density (fockCarrier F C))
    {L N B : ℝ} (hL : 0 < L) (hN : 0 < N) (hB : 0 ≤ B) (k : ℕ)
    (hMoment : (∫⁻ e, ENNReal.ofReal (e ^ k)
      ∂Measure.sum (fun j => F.number.law (κ.vec j : H.E))) ≤ ENNReal.ofReal B) :
    (stateLaw (installCarrierDensity F C κ L) F.number).real (Ici N) ≤ B / N ^ k := by
  have h := installedCarrier_numberTail F C κ hL hN k hMoment
  rw [← ENNReal.ofReal_div_of_pos (pow_pos hN k)] at h
  simpa only [measureReal_def, ENNReal.toReal_ofReal (div_nonneg hB (pow_nonneg hN.le k))] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top h

/-- A cutoff allowed to grow at any fixed positive power controls every
fixed polynomial graph budget. The moment order is chosen once at the
fixed stage and the bound is uniform in that stage's dates. -/
theorem calibrationCountTail_polynomial {R N B C d : ℝ} (hR : 1 ≤ R) (hN : 0 < N)
    (hB : 0 ≤ B) (hd : 0 ≤ d) (s e : ℕ) (hCut : R ≤ N ^ s)
    (hGraph : d ≤ C * R ^ e) :
    R * (√(B / N ^ (2 * (s * (e + 2)))) * d) ≤ (√B * C) / R := by
  have hR' : 0 < R := zero_lt_one.trans_le hR
  have hPow : R ^ (e + 2) ≤ N ^ (s * (e + 2)) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ hR'.le hCut _
  rw [Real.sqrt_div hB, Nat.mul_comm 2 _, pow_mul, Real.sqrt_sq (pow_nonneg hN.le _)]
  have hInv : √B / N ^ (s * (e + 2)) ≤ √B / R ^ (e + 2) :=
    div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (pow_pos hR' _) hPow
  calc
    _ ≤ R * (√B / R ^ (e + 2) * (C * R ^ e)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul hInv hGraph hd (div_nonneg (Real.sqrt_nonneg _) (pow_nonneg hR'.le _))) hR'.le
    _ = _ := by
      rw [pow_add, pow_two]
      field_simp [hR'.ne']

end QG.Scalar.Integration
