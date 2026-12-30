import QG.Scalar.Scattering.UpperClock.Operators.UpperInsertionGraph
import QG.Scalar.Scattering.UpperClock.Operators.UpperCellClip
import QG.Spectral.Continuous

/-! The energy commutator on one physical upper cell retains its actual
width by subtraction of the cell midpoint. -/

noncomputable section
open Set MeasureTheory QG.Spectral
open scoped Classical

namespace QG.Scalar.Fields

open ScalarModel Recognition Canonical Canonical.UpperClock Canonical.RadialDelay Scattering
open private boundedAdd boundedSmul from QG.Spectral.Continuous

variable {c : Constants} {x : Realized c} {M : UpperMesh}

private def upperEnergyWidth (c : Constants) (M : UpperMesh) (i : ℕ) : ℝ :=
  c.mass * (M.edge (i+1) - M.edge i)

private def upperEnergyMidpoint (c : Constants) (M : UpperMesh) (i : ℕ) : ℝ :=
  (c.mass * M.edge i + c.mass * M.edge (i+1)) / 2

/-- The bounded physical energy, zero off the original upper cell. -/
def rareReturnUpperCellEnergy (x : Realized c) (M : UpperMesh) (i : ℕ) : Op x.H :=
  x.F.energy.bounded ((cellEvent c M i).indicator freq)

private theorem upperEnergyWidth_nonneg (c : Constants) (M : UpperMesh) (i : ℕ) :
    0 ≤ upperEnergyWidth c M i :=
  mul_nonneg (planck_pos c).le (sub_nonneg.mpr (M.ordered.monotone (Nat.le_succ i)))

private theorem upperEnergySymbol_borel (c : Constants) (M : UpperMesh) (i : ℕ) :
    IsBoundedBorel ((cellEvent c M i).indicator freq) := by
  refine ⟨freqMeas.indicator (cellEvent_measurable c M i), c.mass * M.edge (i+1), fun e => ?_⟩
  have he (k : ℕ) : 0 ≤ M.edge k :=
    M.low.le.trans (M.first ▸ M.ordered.monotone (Nat.zero_le k))
  by_cases h : e ∈ cellEvent c M i
  · rw [indicator_of_mem h, freq, Complex.norm_real, Real.norm_eq_abs]
    rw [cellEvent_eq_Ico] at h
    rw [abs_of_nonneg ((mul_nonneg (planck_pos c).le (he i)).trans h.1)]
    exact h.2.le
  · rw [indicator_of_notMem h, norm_zero]
    exact mul_nonneg (planck_pos c).le (he (i+1))

/-- The bounded cell energy agrees with the maximal energy on every
incident vector already projected into the cell. -/
theorem rareReturn_upperCellEnergy_graph (i : ℕ) (v : x.H.E)
    (hv : cellProjection x M i v = v) :
    Graph x.F.energy.operator v (rareReturnUpperCellEnergy x M i v) := by
  let U := cellEvent c M i
  have hU : MeasurableSet U := cellEvent_measurable c M i
  have hmem : ∀ᵐ e ∂x.F.energy.law v, e ∈ U := by
    have hp : ∀ᵐ e ∂x.F.energy.law (x.F.energy.P U v), e ∈ U := by
      rw [projLaw x.F.energy hU]
      exact ae_restrict_mem hU
    rwa [show x.F.energy.P U v = v from hv] at hp
  exact (graphCongr x.F.energy freqMeas (upperEnergySymbol_borel c M i).1
    (hmem.mono fun e he => (indicator_of_mem he (f := freq)).symm)).mpr
    (graphBounded x.F.energy (upperEnergySymbol_borel c M i) v)

private def upperMidpointSymbol (c : Constants) (M : UpperMesh) (i : ℕ) : ℝ → ℂ :=
  (cellEvent c M i).indicator (fun e => ((e - upperEnergyMidpoint c M i : ℝ) : ℂ))

private theorem upperMidpointSymbol_norm (c : Constants) (M : UpperMesh) (i : ℕ) (e : ℝ) :
    ‖upperMidpointSymbol c M i e‖ ≤ upperEnergyWidth c M i / 2 := by
  by_cases h : e ∈ cellEvent c M i
  · rw [upperMidpointSymbol, indicator_of_mem h, Complex.norm_real, Real.norm_eq_abs, abs_le]
    rw [cellEvent_eq_Ico] at h
    rcases h with ⟨hl, hu⟩
    unfold upperEnergyWidth upperEnergyMidpoint
    rw [mul_sub]
    constructor <;> linarith
  · rw [upperMidpointSymbol, indicator_of_notMem h, norm_zero]
    exact div_nonneg (upperEnergyWidth_nonneg c M i) (by norm_num)

private theorem upperMidpointSymbol_borel (c : Constants) (M : UpperMesh) (i : ℕ) :
    IsBoundedBorel (upperMidpointSymbol c M i) :=
  ⟨(measurable_id.sub measurable_const).complex_ofReal.indicator (cellEvent_measurable c M i),
    _, upperMidpointSymbol_norm c M i⟩

private theorem upperCellEnergy_split (i : ℕ) :
    rareReturnUpperCellEnergy x M i = x.F.energy.bounded (upperMidpointSymbol c M i) +
      (upperEnergyMidpoint c M i : ℂ) • cellProjection x M i := by
  let U := cellEvent c M i
  let g := upperMidpointSymbol c M i
  let m : ℂ := upperEnergyMidpoint c M i
  have hU : MeasurableSet U := cellEvent_measurable c M i
  have he : U.indicator freq = g + m • ind U := by
    ext e
    by_cases h : e ∈ U
    · change e ∈ cellEvent c M i at h
      simp [g, m, U, upperMidpointSymbol, ind, h, freq]
    · change e ∉ cellEvent c M i at h
      simp [g, m, U, upperMidpointSymbol, ind, h]
  apply ContinuousLinearMap.ext
  intro v
  change x.F.energy.bounded (U.indicator freq) v =
    x.F.energy.bounded g v + m • x.F.energy.P U v
  rw [he, boundedAdd _ (upperMidpointSymbol_borel c M i) (bbSmul m (indBB hU)),
    boundedSmul _ m (indBB hU), boundedInd _ hU]

/-- A bounded map reducing the original cell has energy commutator at
most its operator norm times the physical cell width. This applies to
the protected compression and to the closed cell unitary. -/
theorem rareReturn_upperCellEnergy_commutator (i : ℕ) (D : Op x.H)
    (hD : Commute D (cellProjection x M i)) :
    ‖rareReturnUpperCellEnergy x M i * D - D * rareReturnUpperCellEnergy x M i‖ ≤
      c.mass * (M.edge (i+1) - M.edge i) * ‖D‖ := by
  let B := x.F.energy.bounded (upperMidpointSymbol c M i)
  have hB : ‖B‖ ≤ upperEnergyWidth c M i / 2 :=
    boundedNorm _ (upperMidpointSymbol_borel c M i)
      (div_nonneg (upperEnergyWidth_nonneg c M i) (by norm_num)) (upperMidpointSymbol_norm c M i)
  have h : rareReturnUpperCellEnergy x M i * D - D * rareReturnUpperCellEnergy x M i =
      B * D - D * B := by
    rw [upperCellEnergy_split, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, hD.eq]
    abel
  rw [h]
  calc
    _ ≤ ‖B * D‖ + ‖D * B‖ := norm_sub_le _ _
    _ ≤ ‖B‖ * ‖D‖ + ‖D‖ * ‖B‖ := add_le_add (norm_mul_le ..) (norm_mul_le ..)
    _ ≤ (upperEnergyWidth c M i / 2) * ‖D‖ + ‖D‖ * (upperEnergyWidth c M i / 2) :=
      add_le_add (mul_le_mul_of_nonneg_right hB (norm_nonneg _))
        (mul_le_mul_of_nonneg_left hB (norm_nonneg _))
    _ = _ := by unfold upperEnergyWidth; ring

end QG.Scalar.Fields
