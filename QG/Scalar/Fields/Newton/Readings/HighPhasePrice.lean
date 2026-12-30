import QG.Scalar.Fields.Newton.Readings.HighPhaseLow
import QG.Scalar.Laboratory.Newton.Flow.NewtonKernelPair

/-! Fixed-scale estimates for the band equation and the low-frequency
label derivative. The bound may depend on all finite trial parameters. -/

noncomputable section

open Set
open scoped ContDiff

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Laboratory Geometry.Dirichlet

set_option autoImplicit false
set_option synthInstance.maxSize 4096

private abbrev E := ↥freeSpace

/-- On the part of the phase ball that can meet the mass cutoff,
the bounded derivative is used to extend the band equation. The low
test is used to differentiate the physical weighted displacement. -/
def HighPhasePrice (Z : Set E) (f : E → ℝ) : Prop :=
  NewtonKernelPair f ∧ ContDiff ℝ ∞ (newtonGradient f) ∧
    ∃ C ≥ (0:ℝ), (∀ z ∈ Z, |f z| ≤ C ∧ ‖newtonGradient f z‖ ≤ C ∧
      ‖fderiv ℝ (newtonGradient f) z‖ ≤ C) ∧
      ∀ {u : ℝ}, u ∈ Ioc (0:ℝ) 1 → ∀ {y v : Amp}, X 2 y →
        Amplitude (weightAmp newtonInverseFrequency y) →
        X 2 v → (∀ k, u ≤ ‖k‖ → v k = 0) → newtonPoint y ∈ Z →
        NewtonLowSlope (newtonPoint y) (newtonPoint v) f (C * newtonLowPrice u y v)

theorem HighPhasePrice.mono {Z W : Set E} {f : E → ℝ}
    (hf : HighPhasePrice Z f) (h : W ⊆ Z) : HighPhasePrice W f := by
  obtain ⟨pair,smooth,C,hC,bound,low⟩ := hf
  exact ⟨pair,smooth,C,hC,fun z hz => bound z (h hz),
    fun {_} hu {_ _} hy hw hv hs hz => low hu hy hw hv hs (h hz)⟩

end QG.Scalar.Fields
