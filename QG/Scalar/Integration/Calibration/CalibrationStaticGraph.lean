import QG.Scalar.Geometry.Normalization.CalibrationEnergyComparison
import QG.Scalar.Geometry.Normalization.CalibrationRelativeCharge
import QG.Witness.Frames

/-! Fitted graph comparisons for two readings of the same Gaussian density. -/

noncomputable section

open MeasureTheory
open scoped InnerProductSpace ENNReal

namespace QG.Scalar.Integration

open ScalarModel Boson Witness QG.Scalar.Geometry.PriorGaussian

variable {c : Constants} {x : Realized c}

/-- The unitary taking the original density columns into the exact
spectral coordinates for one static reading. -/
def calibrationReadFrame (E : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (f s : Amp) : Unitary x.H x.H :=
  (((x.F.D s).trans (E.W S B f)).trans x.J).trans x.energyMap

/-- The columns used in the static spectral law, including the original
ordinary recentering and both maps from the registered cut. -/
def calibrationSpectralState (E : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (density : State x.H) (f s : Amp) : State x.H :=
  inFrame (calibrationReadFrame E S B f s) density

/-- The fitted operator can be tested on the exact static spectral
columns. The normal-state remainder costs the single square-summed error
of those columns in the spectral Hilbert norm. -/
theorem staticCalibrationMean_graphBound (E : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (density : State x.H) (f s : Amp) (actual fitted : lp (fun _ : ℕ => x.H.E) 2)
    (hGraph : ∀ j, Graph x.F.energy.operator
      ((calibrationSpectralState E S B density f s).vec j) (actual j)) :
    Integrable id (staticCalibrationLaw E S B density f s) ∧
      |staticCalibrationMean E S B density f s -
        (∑' j, ⟪(calibrationSpectralState E S B density f s).vec j, fitted j⟫_ℂ).re| ≤
      ‖actual - fitted‖ :=
  operatorMoment_approximation x.F.energy (calibrationSpectralState E S B density f s)
    actual fitted hGraph (freeOrbit x.F c.quantum).positive

/-- The signed difference between two readings on the same recentered
density is controlled by their fitted difference and the two graph
remainders. The multiplier `R` is the original calibration scale. -/
theorem staticCalibrationMean_relativeGraphBound (E : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (density : State x.H) (f b s : Amp) {R : ℝ} (hR : 0 ≤ R)
    (actualBefore actualAfter fitBefore fitAfter : lp (fun _ : ℕ => x.H.E) 2)
    (hBefore : ∀ j, Graph x.F.energy.operator
      ((calibrationSpectralState E S B density f s).vec j) (actualBefore j))
    (hAfter : ∀ j, Graph x.F.energy.operator
      ((calibrationSpectralState E S B density (f + b) s).vec j) (actualAfter j)) :
    let C := (∑' j, ⟪(calibrationSpectralState E S B density f s).vec j, fitBefore j⟫_ℂ).re
    let M := (∑' j, ⟪(calibrationSpectralState E S B density (f + b) s).vec j, fitAfter j⟫_ℂ).re
    |R * (staticCalibrationMean E S B density (f + b) s -
      staticCalibrationMean E S B density f s) - R * (M - C)| ≤
      R * (‖actualAfter - fitAfter‖ + ‖actualBefore - fitBefore‖) := by
  intro C M
  let X := staticCalibrationMean E S B density (f + b) s
  let Y := staticCalibrationMean E S B density f s
  change |R * (X - Y) - R * (M - C)| ≤ _
  rw [show R * (X - Y) - R * (M - C) = R * ((X - M) - (Y - C)) by ring,
    abs_mul, abs_of_nonneg hR]
  apply mul_le_mul_of_nonneg_left _ hR
  exact (abs_sub _ _).trans (add_le_add
    (staticCalibrationMean_graphBound E S B density (f + b) s actualAfter fitAfter hAfter).2
    (staticCalibrationMean_graphBound E S B density f s actualBefore fitBefore hBefore).2)

private def densityColumns {H : Hilbert} (ρ : State H) : lp (fun _ : ℕ => H.E) 2 :=
  ⟨ρ.vec, memℓp_gen (by simpa using ρ.trace_one.summable)⟩

private theorem densityColumns_norm {H : Hilbert} (ρ : State H) :
    ‖densityColumns ρ‖ = 1 := by
  have h := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (densityColumns ρ)
  have h' : ‖densityColumns ρ‖^2 = 1 := by
    simpa [densityColumns, ρ.trace_one.tsum_eq] using h
  nlinarith [norm_nonneg (densityColumns ρ)]

private theorem staticCalibrationMean_eq_pulledGraph_lp
    (E : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (ρ : State x.H) (f s : Amp) (z : lp (fun _ : ℕ => x.H.E) 2)
    (hGraph : ∀ j, Graph x.F.energy.operator (calibrationReadFrame E S B f s (ρ.vec j))
      (calibrationReadFrame E S B f s (z j))) :
    staticCalibrationMean E S B ρ f s = (⟪densityColumns ρ, z⟫_ℂ).re := by
  let U := calibrationReadFrame E S B f s
  let w : lp (fun _ : ℕ => x.H.E) 2 := ⟨fun j => U (z j), memℓp_gen (by
    simpa only [U.norm_map] using (lp.memℓp z).summable
      (by norm_num : 0 < (2 : ℝ≥0∞).toReal))⟩
  have h := (staticCalibrationMean_graphBound E S B ρ f s w w hGraph).2
  rw [sub_self, norm_zero] at h
  have hExact := sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm h (abs_nonneg _)))
  rw [hExact, lp.inner_eq_tsum]
  congr 1
  apply tsum_congr
  intro j
  exact U.inner_map_map (ρ.vec j) (z j)

theorem staticCalibrationMean_eq_pulledGraph
    (E : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (ρ : State x.H) (f s : Amp) (z : lp (fun _ : ℕ => x.H.E) 2)
    (hGraph : ∀ j, Graph x.F.energy.operator (calibrationReadFrame E S B f s (ρ.vec j))
      (calibrationReadFrame E S B f s (z j))) :
    staticCalibrationMean E S B ρ f s = (∑' j, ⟪ρ.vec j, z j⟫_ℂ).re := by
  rw [staticCalibrationMean_eq_pulledGraph_lp E S B ρ f s z hGraph, lp.inner_eq_tsum]
  rfl

/-- Subtract the two operator graphs after transporting both outputs
back to the original density columns. Any common operator error cancels
before taking the square-summed norm. -/
theorem staticCalibrationMean_relativePulledGraphBound
    (E : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (ρ : State x.H) (f b s : Amp) {R : ℝ} (hR : 0 ≤ R)
    (before after fitted : lp (fun _ : ℕ => x.H.E) 2)
    (hBefore : ∀ j, Graph x.F.energy.operator (calibrationReadFrame E S B f s (ρ.vec j))
      (calibrationReadFrame E S B f s (before j)))
    (hAfter : ∀ j, Graph x.F.energy.operator (calibrationReadFrame E S B (f + b) s (ρ.vec j))
      (calibrationReadFrame E S B (f + b) s (after j))) :
    |R * (staticCalibrationMean E S B ρ (f + b) s - staticCalibrationMean E S B ρ f s)
      - R * (∑' j, ⟪ρ.vec j, fitted j⟫_ℂ).re| ≤ R * ‖after - before - fitted‖ := by
  rw [staticCalibrationMean_eq_pulledGraph_lp E S B ρ f s before hBefore,
    staticCalibrationMean_eq_pulledGraph_lp E S B ρ (f + b) s after hAfter]
  let v := densityColumns ρ
  change |R * ((⟪v, after⟫_ℂ).re - (⟪v, before⟫_ℂ).re)
    - R * (∑' j, ⟪v j, fitted j⟫_ℂ).re| ≤ _
  rw [← lp.inner_eq_tsum, ← mul_sub, ← Complex.sub_re, ← inner_sub_right,
    ← Complex.sub_re, ← inner_sub_right, abs_mul, abs_of_nonneg hR]
  apply mul_le_mul_of_nonneg_left _ hR
  exact (Complex.abs_re_le_norm _).trans (by
    simpa only [v, densityColumns_norm, one_mul] using
      (norm_inner_le_norm (𝕜 := ℂ) v (after - before - fitted)))

end QG.Scalar.Integration
