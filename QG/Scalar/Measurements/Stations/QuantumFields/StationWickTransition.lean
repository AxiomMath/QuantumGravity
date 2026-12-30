import QG.Scalar.Measurements.Stations.QuantumFields.StationWickAverage
import QG.Scalar.Measurements.Stations.QuantumFields.StationWickColumn
import QG.Scalar.Measurements.Stations.QuantumFields.StationWickLine

/-! Differentiate the smoothed writer with a single Stone insertion on the original input. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Boson QG.Recognition QG.Witness QG.Scalar.Laboratory GaussianPolynomial

set_option autoImplicit false
set_option maxHeartbeats 1100000

variable {H : Hilbert} {ι : Type} [Fintype ι] {n : ℕ} {h : ℝ}

private theorem stationWickLine_cost (hh : 0 < h) :
    ‖-1 / h‖ = h⁻¹ := by rw [norm_div, norm_neg, norm_one, Real.norm_of_nonneg hh.le, one_div]

/-- Compare individual Weyls on the maximal graph of the difference. -/
theorem stationWickTransition_label (A B : FaceWickCubic) (hh : 0 < h)
    (S : Sectors H) (b : WhiteBasis) (f : Amp) {v y : H.E}
    (hy : Graph (((A.form (shift f)).sub (B.form (shift f))).stoneSpectrum S b).operator v y) :
    ‖A.weyl h S b f v - B.weyl h S b f v‖ ≤ h⁻¹ * ‖y‖ := by
  have hBound := norm_image_sub_le_of_norm_deriv_le_segment_01' (C := h⁻¹ * ‖y‖)
    (f := fun t => (stationWickLine A B t).weyl h S b f v)
    (f' := fun t => (-1 / h) • (Complex.I • (stationWickLine A B t).weyl h S b f y))
    (fun t _ => (stationWickLine_hasDerivAt A B h S b f t hy).hasDerivWithinAt)
    (fun t _ => by simp only [norm_smul, stationWickLine_cost hh, Complex.norm_I, one_mul,
      LinearIsometryEquiv.norm_map, le_refl])
  simpa only [stationWickLine_weyl_one, stationWickLine_weyl_zero] using hBound

private theorem stationWickTransition_deriv (A B : FaceWickCubic) (h : ℝ)
    (S : Sectors H) (b : WhiteBasis) (r : ι → ℕ) (f : ι → Amp) (a : ι → ℂ)
    (p : ι → Fin n → ℝ) (v : H.E) (y : ι → H.E)
    (hy : ∀ i, Graph (((A.form (shift (f i))).sub (B.form (shift (f i)))).stoneSpectrum S b).operator
      v (y i)) (t : ℝ) :
    HasDerivAt (fun s => stationWickAverage (stationWickLine A B s) h S b r f a p v)
      ((-1 / h) • (Complex.I • (∑ i, envelope (p i) ^ 3 •
        stationWickTerm (stationWickLine A B t) h S b r f a i (y i)))) t := by
  simp only [stationWickAverage, Finset.smul_sum]
  apply HasDerivAt.fun_sum
  intro i _
  let T := envelope (p i) ^ 3 • (a i • idleAxis H (r i))
  have hd := (T.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t
    (stationWickLine_hasDerivAt A B h S b (f i) t (hy i))
  change HasDerivAt (fun s => T ((stationWickLine A B s).weyl h S b (f i) v))
    (T ((-1 / h) • (Complex.I • (stationWickLine A B t).weyl h S b (f i) (y i)))) t at hd
  rw [T.map_smul_of_tower, map_smul] at hd
  exact hd

/-- The mean-value bound is independent of the number of idle entries,
the finite nuclear rank and the sum of absolute coefficients. -/
theorem stationWickTransition_average {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A B : FaceWickCubic) (hh : 0 < h) (S : Sectors H) (b : WhiteBasis)
    (r : ι → ℕ) (f : ι → Amp) (a : ι → ℂ) (hf : ∀ i, Amplitude (f i))
    (g : Fin n → Amp) (hg : ∀ j, Amplitude (g j)) (u : Fin n → E)
    (v : H.E) (Y : StationWickColumn E H.E) {D : ℝ} (hD : 0 ≤ D) (hY : Y.Bound D)
    (hy : ∀ i, Graph (((A.form (shift (f i))).sub (B.form (shift (f i)))).stoneSpectrum S b).operator
      v (Y.eval (∑ j, (pairAmp (g j) (f i)).re • u j))) :
    let p := fun i j => (pairAmp (g j) (f i)).re
    let U := Real.sqrt (∑ j, ‖u j‖ ^ 2)
    ‖stationWickAverage A h S b r f a p v - stationWickAverage B h S b r f a p v‖ ≤
      h⁻¹ * D * (U + U ^ 2 + U ^ 3) * ‖stationWickPolynomial A h S b r f a‖ := by
  intro p U
  let y := fun i => Y.eval (∑ j, p i j • u j)
  let F := fun t => stationWickAverage (stationWickLine A B t) h S b r f a p v
  let T := stationWickPolynomial A h S b r f a
  let M := fun t i => stationWickTerm (stationWickLine A B t) h S b r f a i
  let G := fun t => ∑ i, envelope (p i) ^ 3 • M t i (y i)
  have hG (t : ℝ) : ‖(-1 / h) • (Complex.I • G t)‖ ≤ h⁻¹ * D * (U + U^2 + U^3) * ‖T‖ := by
    have hs : ‖G t‖ ≤ ‖T‖ * D * (U + U^2 + U^3) :=
      hY.average_norm hD u p (fun i => ((M t i).restrictScalars ℝ).toLinearMap) (norm_nonneg T)
        (stationWickTerm_norm (stationWickLine A B t) A h S b r f a hf g hg)
    rw [norm_smul, norm_smul, stationWickLine_cost hh, Complex.norm_I, one_mul]
    exact (mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr hh.le)).trans_eq (by ring)
  have hBound := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (C := h⁻¹ * D * (U + U^2 + U^3) * ‖T‖) (f := F) (f' := fun t => (-1 / h) • (Complex.I • G t))
    (fun t _ => (stationWickTransition_deriv A B h S b r f a p v y hy t).hasDerivWithinAt)
    (fun t _ => hG t)
  simpa only [F, stationWickAverage, stationWickTerm, stationWickLine_weyl_one,
    stationWickLine_weyl_zero] using hBound

end QG.Scalar.Measurements.Stations
