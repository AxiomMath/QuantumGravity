import QG.Scalar.Measurements.NullFaces.WhiteCoordinates.FaceOneDateDyadicSectionEnergy

/-! Maximal diagonal graph bounds for the original signed phase on each finite section. -/

noncomputable section

open MeasureTheory QG.ScalarModel QG.Oscillator QG.Boson QG.Recognition QG.Spectral
open QG.Scalar.Evaporation.TerminalMarkedProjection QG.Scalar.Evaporation.TerminalPhaseGraph
open scoped ENNReal

namespace QG.Scalar.Laboratory

open private coordL2 from QG.Scalar.Laboratory.Resets.ResetNumber
open private occupationGrid from QG.Scalar.Laboratory.Resets.CoordinateLowerSector
open private occupationCoeff from QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateSchwartzRemovalMass

variable {n : ℕ}

private theorem graphMass (a : Occupation n → ℝ) (f : SchwartzMap (Coord n) ℂ) {y : Osc n}
    (h : Graph (basisSpectrum (occupationGrid n) a).operator (coordL2 f) y) :
    oneDateSchwartzOccupationMass (fun v => (a v)^2) f = ENNReal.ofReal (‖y‖^2) := by
  let b := occupationGrid n
  have hNorm := basisMoment b a freqMeas h
  have hCoeff (v : Occupation n) :
      ‖freq (a v) * b.repr (coordL2 f) v‖^2 = (a v)^2 * ‖occupationCoeff f v‖^2 := by
    have hRep : b.repr (coordL2 f) v = occupationCoeff f v := b.repr_apply_apply (coordL2 f) v
    rw [hRep]
    simp [freq, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hN := hNorm.congr_fun (fun v => (hCoeff v).symm)
  calc
    _ = ∑' v : Occupation n, ENNReal.ofReal ((a v)^2 * ‖occupationCoeff f v‖^2) := by
      simp only [oneDateSchwartzOccupationMass, ENNReal.ofReal_mul (sq_nonneg _)]
    _ = ENNReal.ofReal (∑' v : Occupation n, (a v)^2 * ‖occupationCoeff f v‖^2) :=
      (ENNReal.ofReal_tsum_of_nonneg (fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)) hN.summable).symm
    _ = _ := congrArg ENNReal.ofReal hN.tsum_eq

private theorem price_finite (m : ℕ) (t : ℝ) {K : ℝ≥0∞} (hK : K ≠ ∞) :
    oneDateCubicEnergyPrice m t K ≠ ∞ := by
  unfold oneDateCubicEnergyPrice
  refine ENNReal.mul_ne_top ?_ (ENNReal.mul_ne_top
    (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)) (ENNReal.pow_ne_top ?_))
  · unfold oneDateStirlingPrice
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.sum_ne_top.mpr (fun _ _ =>
      ENNReal.sum_ne_top.mpr (fun _ _ => ENNReal.ofReal_ne_top)),
        ENNReal.sum_ne_top.mpr (fun _ _ => ENNReal.sum_ne_top.mpr (fun _ _ => ENNReal.ofReal_ne_top))⟩
  · exact max_lt (by simp) ((ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hK)).lt_top) |>.ne

/-- The same statement gives the integer-order norm graph on each finite section,
with the literal coordinate unitary and all dyadic spectator modes. -/
theorem oneDateDyadicSection_graph_le (b : WhiteBasis) (band : ℕ → ℤ)
    (hs : ∀ i, WhiteSupported (whiteDyadicBand (band i)) (b i))
    (R : WhiteTensor) (hR : CubicSymmetric (tensorCoeff R b)) (p k m : ℕ)
    (hDim : 0 < p+k) (hm : 0 < m) (t : ℝ) (f : SchwartzMap (Coord (p+k)) ℂ)
    (K : ℝ≥0∞) (hFin : K ≠ ∞)
    (hK : ∀ (D : ℝ) (hD : 1 ≤ D),
      ENNReal.ofReal (‖map3 (whiteWickTruncatedWeight m hD)
        (whiteWickTruncatedWeight m hD) (whiteWickTruncatedWeight m hD) R‖^2) ≤ K) :
    let B := padCoordinateCubic k (fun i j l : Fin p => tensorCoeff R b i j l)
    let A := fun s (v : Occupation (p+k)) =>
      (1 + ∑ i : Fin (p+k), oneDateDyadicAdditiveWeight band i * (v i : ℝ))^s
    ∀ z : Osc (p+k), Graph (basisSpectrum (occupationGrid (p+k)) (A (3*m+1))).operator (coordL2 f) z →
      ∃ y, Graph (basisSpectrum (occupationGrid (p+k)) (A m)).operator
        (coordinateCubicMultiplier B t (coordL2 f)) y ∧
      ‖y‖ ≤ Real.sqrt (oneDateCubicEnergyPrice m t K).toReal * ‖z‖ := by
  intro B A z hz
  have h : oneDateSchwartzOccupationMass (fun v => (A m v)^2) (cubicPhaseSchwartz B t f) ≤
      oneDateCubicEnergyPrice m t K *
        oneDateSchwartzOccupationMass (fun v => (A (3*m+1) v)^2) f := by
    simp only [A, ← pow_mul, Nat.mul_comm m 2, Nat.mul_comm (3*m+1) 2]
    exact oneDateDyadicSection_additiveMoment_le b band hs R hR p k m hDim hm t f K hK
  rw [graphMass (A (3*m+1)) f hz] at h
  let C := Real.sqrt (oneDateCubicEnergyPrice m t K).toReal
  have hc : 0 ≤ C := Real.sqrt_nonneg _
  have hcSq : ENNReal.ofReal (C^2) = oneDateCubicEnergyPrice m t K := by
    rw [show C^2 = (oneDateCubicEnergyPrice m t K).toReal from Real.sq_sqrt ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (price_finite m t hFin)]
  rw [← hcSq, ← ENNReal.ofReal_mul (sq_nonneg _), ← mul_pow] at h
  obtain ⟨y, hy, hyNorm⟩ := oneDateSchwartzOccupationGraph_of_mass (A m)
    (cubicPhaseSchwartz B t f) (mul_nonneg hc (norm_nonneg z)) h
  exact ⟨y, by simpa only [coordL2, cubicPhaseSchwartz_toLp] using hy, hyNorm⟩

end QG.Scalar.Laboratory
