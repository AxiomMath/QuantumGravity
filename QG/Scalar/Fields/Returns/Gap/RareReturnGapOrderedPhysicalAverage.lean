import QG.Scalar.Fields.Returns.Gap.RareReturnGapOrderedInstalledRows

/-! Passage from the two literal signed spectral averages to the
bounded ordered Lebesgue blocks on the low-occupation rows. -/

noncomputable section

open MeasureTheory
open scoped ComplexConjugate
namespace QG.Scalar.Fields
open ScalarModel
open private SplitPlane incidentMeasure splitMeasure from QG.Scalar.Fields.Returns.Gap.RareReturnGapSpectator
open private gapTransfer gapSquareTransfer from QG.Scalar.Fields.Returns.Gap.RareReturnGapCompression
open private cutDyad from QG.Scalar.Fields.Returns.Laws.RareScalarFilters
open private orderedAverage from QG.Scalar.Fields.Returns.Gap.RareReturnGapOrderedAverages

/-- The spectral averaging profiles and actual energy and square energy widths for a single
dyad. -/
structure RareReturnOrderedShellAverages (c : Constants) (D : RareGapCut) (n : ℕ) where
  energyProfile : ℝ → ℂ
  squareProfile : ℝ → ℂ
  energyWidth : ℝ
  squareWidth : ℝ
  energyPositive : 0 < energyWidth
  squarePositive : 0 < squareWidth
  energyFlat : ∀ x : ℝ, |x| ≤ 1 →
    (∫ s : ℝ, energyProfile s * Complex.exp ((s*x : ℝ) * Complex.I)) = 1
  squareFlat : ∀ x : ℝ, |x| ≤ 1 →
    (∫ s : ℝ, squareProfile s * Complex.exp ((s*x : ℝ) * Complex.I)) = 1
  energyCover : 2*c.hbar / cutDyad D.first n ≤ energyWidth
  squareCover : 2*c.hbar^2 / (cutDyad D.first n)^2 ≤ squareWidth

def rareReturn_ordered_shellAverage {c : Constants} {D : RareGapCut} {n : ℕ}
    (A : RareReturnOrderedShellAverages c D n) (z : SplitPlane) (x : ℂ) : ℂ :=
  orderedAverage A.squareProfile (gapSquareTransfer c z / A.squareWidth)
    (orderedAverage A.energyProfile (gapTransfer c z / A.energyWidth) x)

def rareReturn_ordered_shellAverageReverse {c : Constants} {D : RareGapCut} {n : ℕ}
    (A : RareReturnOrderedShellAverages c D n) (z : SplitPlane) (x : ℂ) : ℂ :=
  orderedAverage A.squareProfile (-(gapSquareTransfer c z / A.squareWidth))
    (orderedAverage A.energyProfile (-(gapTransfer c z / A.energyWidth)) x)

private theorem physical_average_blocks {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) [SigmaFinite ν]
    {c : Constants} {D : RareGapCut} {n : ℕ} (A : RareReturnOrderedShellAverages c D n)
    (K : SplitPlane → ℂ)
    (hA : ∀ z, rareReturn_ordered_shellAverage A z (-Complex.I*K z) = -Complex.I*K z)
    (B Bavg : Lp ℂ 2 (incidentMeasure ν) →L[ℂ] Lp ℂ 2 (splitMeasure ν))
    (hB : ∀ f, B f =ᵐ[splitMeasure ν] fun z => K z.1 * f (z.1.1+z.1.2,z.2))
    (hBavg : ∀ f, Bavg f =ᵐ[splitMeasure ν] fun z =>
      rareReturn_ordered_shellAverage A z.1 (-Complex.I*K z.1) * f (z.1.1+z.1.2,z.2)) :
    Bavg = (-Complex.I) • B ∧ Bavg.adjoint = Complex.I • B.adjoint := by
  have he : Bavg = (-Complex.I) • B := by
    apply ContinuousLinearMap.ext
    intro f
    change Bavg f = (-Complex.I) • B f
    apply Lp.ext
    filter_upwards [hBavg f, hB f, Lp.coeFn_smul (-Complex.I) (B f)] with z hav hz hs
    rw [hav, hs, hA, Pi.smul_apply, smul_eq_mul, hz, mul_assoc]
  refine ⟨he, ?_⟩
  rw [he, map_smulₛₗ]
  simp

/-- Exact block equality for the scalar-incoming mixed row after the
energy average and then the square-energy average. The reverse
coefficient has the conjugate sign and the reversed transfers. -/
theorem rareReturn_ordered_physicalMixed_average {Y : Type*} [MeasurableSpace Y]
    (ν : Measure Y) [SigmaFinite ν] (c : Constants) (cut : ShearCut) (D : RareGapCut)
    (n : ℕ) (i j : Axis) (A : RareReturnOrderedShellAverages c D n)
    (Bavg : Lp ℂ 2 (incidentMeasure ν) →L[ℂ] Lp ℂ 2 (splitMeasure ν))
    (hBavg : ∀ f, Bavg f =ᵐ[splitMeasure ν] fun z =>
      rareReturn_ordered_shellAverage A z.1 (-Complex.I*rareReturn_gapMixedCoefficient c cut D n i j z.1) *
        f (z.1.1+z.1.2,z.2)) :
    let B := rareReturn_gapMixedBlock ν c cut D n i j
    Bavg = (-Complex.I) • B ∧ Bavg.adjoint = Complex.I • B.adjoint ∧
      ∀ z, rareReturn_ordered_shellAverageReverse A z
        (conj (-Complex.I*rareReturn_gapMixedCoefficient c cut D n i j z)) =
        conj (-Complex.I*rareReturn_gapMixedCoefficient c cut D n i j z) := by
  intro B
  have h (z : SplitPlane) := rareReturn_ordered_mixed_averages c cut D n z i j
    A.energyProfile A.squareProfile A.energyFlat A.squareFlat
    A.energyPositive A.squarePositive A.energyCover A.squareCover
  obtain ⟨hUp,hDown⟩ := physical_average_blocks ν A _ (fun z => (h z).1) B Bavg
    (rareReturn_gapMixedBlock_ae ν c cut D n i j) hBavg
  exact ⟨hUp,hDown,fun z => (h z).2⟩

/-- The same signed identity on a tensor-incoming physical vertex.
It applies to the screened tensor branch and to the two-scalar branch. -/
theorem rareReturn_ordered_physicalVertex_average {Y : Type*} [MeasurableSpace Y]
    (ν : Measure Y) [SigmaFinite ν] (c : Constants) (cut : ShearCut) (D : RareGapCut)
    (n : ℕ) (A : RareReturnOrderedShellAverages c D n)
    (V : SplitPlane → ℂ) (hVmeas : Measurable V) (C : ℝ) (hC : 0 ≤ C)
    (hV : ∀ z, rareReturn_gapShell cut D n z ≠ 0 →
      ‖V z‖ ≤ C * rareReturn_splitGreatestLeg z / Real.sqrt (rareReturn_splitLeastLeg z))
    (Bavg : Lp ℂ 2 (incidentMeasure ν) →L[ℂ] Lp ℂ 2 (splitMeasure ν))
    (hBavg : ∀ f, Bavg f =ᵐ[splitMeasure ν] fun z =>
      rareReturn_ordered_shellAverage A z.1 (-Complex.I*rareReturn_gapVertexCoefficient cut D n V z.1) *
        f (z.1.1+z.1.2,z.2)) :
    let B := rareReturn_gapVertexBlock ν cut D n V hVmeas C hC hV
    Bavg = (-Complex.I) • B ∧ Bavg.adjoint = Complex.I • B.adjoint ∧
      ∀ z, rareReturn_ordered_shellAverageReverse A z
        (conj (-Complex.I*rareReturn_gapVertexCoefficient cut D n V z)) =
        conj (-Complex.I*rareReturn_gapVertexCoefficient cut D n V z) := by
  intro B
  have h (z : SplitPlane) := rareReturn_ordered_averages c cut D n z V
    A.energyProfile A.squareProfile A.energyFlat A.squareFlat
    A.energyPositive A.squarePositive A.energyCover A.squareCover
  obtain ⟨hUp,hDown⟩ := physical_average_blocks ν A _ (fun z => (h z).1) B Bavg
    (rareReturn_gapVertexBlock_ae ν cut D n V hVmeas C hC hV) hBavg
  exact ⟨hUp,hDown,fun z => (h z).2⟩

end QG.Scalar.Fields
