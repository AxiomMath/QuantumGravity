import QG.Scalar.Measurements.NullFaces.WhiteCoordinates.FaceOneDateDyadicSectionGraph
import QG.Scalar.Laboratory.Resets.PathResetGraphBudget
import QG.Spectral.Core

/-! Maximal weighted occupation graphs of the two physical reset phases. -/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace QG.Scalar.Laboratory

open ScalarModel Oscillator Approximation Boson Recognition Spectral
open private coordinateId coordL2 from QG.Scalar.Laboratory.Resets.ResetNumber
open private occupationGrid from QG.Scalar.Laboratory.Resets.CoordinateLowerSector
open private tensorSq_pad tensorSq_eq from QG.Scalar.Measurements.NullFaces.WhiteCoordinates.FaceOneDateDyadicSectionEnergy
open private graphMass price_finite from QG.Scalar.Measurements.NullFaces.WhiteCoordinates.FaceOneDateDyadicSectionGraph

variable {n : ℕ}

private abbrev sectionPower (w : ℕ → ℝ) (n d : ℕ) :=
  let W := Fin.append (fun i : Fin n => w i.val) (fun _ : Fin 4 => (1 : ℝ))
  (basisSpectrum (occupationGrid (n+4)) (fun v => (1 + ∑ i, W i * (v i : ℝ)) ^ d)).operator

private theorem cubicPower_graph (B : CoordinateCubic n) (hB : CubicSymmetric B)
    (hn : 0 < n) (W : Fin n → ℝ) (hW : ∀ i, 1 ≤ W i) (t : ℝ) {d : ℕ} (hd : 0 < d)
    {K : ℝ≥0∞} (hK : K ≠ ∞)
    (hMass : oneDateCubicTensorSq B (fun i => ENNReal.ofReal (((W i)^d)^2)) ≤ K)
    {u y : (oscillatorSpace n).E} :
    let a (j : ℕ) (v : Occupation n) := (1 + ∑ i, W i * (v i : ℝ)) ^ j
    Graph (basisSpectrum (occupationGrid n) (a (3*d+1))).operator u y →
      ∃ z, Graph (basisSpectrum (occupationGrid n) (a d)).operator
        (coordinateCubicMultiplier B t u) z ∧
      ‖z‖ ≤ Real.sqrt (oneDateCubicEnergyPrice d t K).toReal * ‖y‖ := by
  intro a hy
  let V : Unitary (oscillatorSpace n) (oscillatorSpace n) := coordinateCubicMultiplier B t
  let C := Real.sqrt (oneDateCubicEnergyPrice d t K).toReal
  have hC : 0 ≤ C := Real.sqrt_nonneg _
  have hCore := (basisDiagonal (occupationGrid n) (a (3*d+1))).core (basisTotal _) freqMeas
  change IsGraphCore (basisSpectrum (occupationGrid n) (a (3*d+1))).operator
    (Submodule.span ℂ (Set.range (occupationGrid n)) : Set _) at hCore
  rw [span_occupationBasis one_pos (coordinateId n)] at hCore
  refine extendGraphBound hCore (multClosed _ freqMeas)
    V.toLinearIsometry.toContinuousLinearMap hC ?_ hy
  rintro _ ⟨p, rfl⟩ z hz
  let f := schwartzRealize one_pos p
  have h : oneDateSchwartzOccupationMass (fun v => (a d v)^2) (cubicPhaseSchwartz B t f) ≤
      oneDateCubicEnergyPrice d t K *
        oneDateSchwartzOccupationMass (fun v => (a (3*d+1) v)^2) f := by
    simp only [a, ← pow_mul, Nat.mul_comm d 2, Nat.mul_comm (3*d+1) 2]
    exact oneDateCubic_additiveMoment_le B hB t d hd W hW hn f K hMass
  rw [graphMass (a (3*d+1)) f hz] at h
  have hC₂ : ENNReal.ofReal (C^2) = oneDateCubicEnergyPrice d t K := by
    rw [show C^2 = (oneDateCubicEnergyPrice d t K).toReal from Real.sq_sqrt ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (price_finite d t hK)]
  rw [← hC₂, ← ENNReal.ofReal_mul (sq_nonneg _), ← mul_pow] at h
  obtain ⟨q, hq, hqNorm⟩ := oneDateSchwartzOccupationGraph_of_mass (a d)
    (cubicPhaseSchwartz B t f) (mul_nonneg hC (norm_nonneg z)) h
  change ∃ q, Graph (basisSpectrum (occupationGrid n) (a d)).operator
    (coordinateCubicMultiplier B t (coordL2 f)) q ∧ ‖q‖ ≤ C * ‖z‖
  exact ⟨q, by simpa only [coordL2, cubicPhaseSchwartz_toLp] using hq, hqNorm⟩

/-- A three-leg mass at order d controls the signed phase on the whole
graph of order 3d+1. The four unchanged memory weights are one. -/
theorem pathResetPhase_powerGraph (B : CoordinateCubic n) (hB : CubicSymmetric B)
    (w : ℕ → ℝ) (hw : ∀ i, 1 ≤ w i) (t : ℝ) {d : ℕ} (hd : 0 < d)
    {D : ℝ} (hMass : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
      (w i.val^d * w j.val^d * w k.val^d * B i j k)^2) ≤ D)
    {u y : (oscillatorSpace (n+4)).E} (hy : Graph (sectionPower w n (3*d+1)) u y) :
    ∃ z, Graph (sectionPower w n d) (coordinateCubicMultiplier (padCoordinateCubic 4 B) t u) z ∧
      ‖z‖ ≤ Real.sqrt (oneDateCubicEnergyPrice d t (ENNReal.ofReal D)).toReal * ‖y‖ := by
  let W := Fin.append (fun i : Fin n => w i.val) (fun _ : Fin 4 => (1 : ℝ))
  have hW (i : Fin (n+4)) : 1 ≤ W i := by
    cases i using Fin.addCases with
    | left j => simpa only [W, Fin.append_left] using hw j.val
    | right j => simp only [W, Fin.append_right, le_refl]
  refine cubicPower_graph _ (padCoordinateCubic_symmetric (m := 4) B hB) (by omega) W hW t hd
    ENNReal.ofReal_ne_top ?_ hy
  rw [tensorSq_pad]
  simp only [W, Fin.append_left]
  rw [tensorSq_eq B (fun i => w i.val ^ d)]
  exact ENNReal.ofReal_le_ofReal hMass

end QG.Scalar.Laboratory
