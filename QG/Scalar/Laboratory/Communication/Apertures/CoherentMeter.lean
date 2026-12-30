import QG.Scalar.Laboratory.Communication.Apertures.CoherentIsometry
import QG.Scalar.BlackHoles.Microscopic.Clocks.ClockAnalysisDilation
import QG.Scalar.Integration.Operations.PreparedFiniteUse
import QG.Witness.SpectralStock
import QG.Cutoffs.Trial

/-! Compress the multiplication resolution on the full reading space
through the physical coherent analysis isometry. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Measurements.Laboratory.CoherentMeter

open ScalarModel ScalarModel.Lab Witness Recognition
open CoherentIsometry
open QG.Scalar.Microscopic.ClockAnalysisDilation (coefficientSpectral)
open private preparedInstrument inclusion_pull from QG.Scalar.Integration.Operations.PreparedFiniteUse

variable {c : Constants} {x : Realized c} {w : Field x} {d : ℕ}

/-- Every finite physical oscillator frame has a coherent readout with
the original matrix elements and a fixed physical vacuum posterior. -/
theorem exists_coherentMeter (A : OscFrame w (Fin d)) :
    ∃ M : Instrument x.H x.H Unit (Readings d), coherentMeter A M := by
  obtain ⟨P, hP, _⟩ := coefficientSpectral
    (H := A.rem) (K := readingHilbert A.rem d) (μ := (volume : Measure (Readings d)))
    (LinearIsometryEquiv.refl ℂ _) id measurable_id
  let ρ := Density.pure x.o (Cutoffs.vacuumNorm x.D)
  let J := analysis A
  refine ⟨preparedInstrument J (terminalRead P ρ), ?_⟩
  intro Z hZ a b u v
  change ⟪A.V a u, (inclusionChannel J).pull ((terminalEvent P ρ Z).pull 1) (A.V b v)⟫_ℂ = _
  rw [terminalPull P ρ hZ, readOne, one_smul, inclusion_pull]
  change ⟪A.V a u, sandwich J.toContinuousLinearMap (P.P Z) (A.V b v)⟫_ℂ = _
  rw [sandwichEntry]
  change ⟪J (A.V a u), P.P Z (J (A.V b v))⟫_ℂ = _
  rw [L2.inner_def]
  have hProjection : P.P Z (J (A.V b v)) =ᵐ[volume] Z.indicator (J (A.V b v)) := by
    exact hP Z hZ (J (A.V b v))
  have hEntry : (fun z => ⟪J (A.V a u) z, P.P Z (J (A.V b v)) z⟫_ℂ) =ᵐ[volume]
      Z.indicator (fun z => ⟪u, v⟫_ℂ * (Lab.coefficient a z * conj (Lab.coefficient b z)) /
        (Real.pi : ℂ) ^ d) := by
    filter_upwards [analysis_apply a u, analysis_apply b v, hProjection] with z hu hv hProj
    by_cases hz : z ∈ Z
    · rw [hProj, indicator_of_mem hz, indicator_of_mem hz, hu, hv, columnValue_inner]
    · rw [hProj, indicator_of_notMem hz, indicator_of_notMem hz, inner_zero_right]
  rw [integral_congr_ae hEntry, integral_indicator hZ, integral_div, integral_const_mul]

end QG.Scalar.Measurements.Laboratory.CoherentMeter
