import QG.Scalar.Laboratory.Newton.Flow.NewtonKernelPair
import QG.Scalar.Laboratory.Newton.Flow.NewtonJetComposition

/-! Normalized variations of a scalar on a family of strong directions,
`sp:II:dy:normalized`. The two additional test slots require only their unweighted norms.
-/

noncomputable section

open scoped ContDiff

namespace QG.Scalar.Fields

open QG.Scalar.Laboratory Geometry.Dirichlet
open private weakNorm from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear

set_option autoImplicit false
set_option synthInstance.maxSize 4096

private abbrev E := ↥freeSpace

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Restrict the base and the differentiated inputs by the same linear
map. The weak test slots can have arbitrary strong norms. -/
structure HighDirectionalJets (k : ℕ) (u : P) (T : P →L[ℝ] E) (d : ℝ)
    (f : E → ℝ) (C : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  value : NewtonJets k u (f ∘ T) C
  first : ∀ v, weakNorm v ≤ d → NewtonJets k u (fun z => fderiv ℝ f (T z) v) C
  second : ∀ v w, weakNorm v ≤ d → weakNorm w ≤ d →
    NewtonJets k u (fun z => fderiv ℝ (fderiv ℝ f) (T z) v w) C

variable {k : ℕ} {u : P} {T : P →L[ℝ] E} {d C D : ℝ} {f : E → ℝ}

theorem HighDirectionalJets.mono (h : HighDirectionalJets k u T d f C) (hCD : C ≤ D) :
    HighDirectionalJets k u T d f D :=
  ⟨h.smooth, h.value.mono hCD, fun v hv => (h.first v hv).mono hCD,
    fun v w hv hw => (h.second v w hv hw).mono hCD⟩

end QG.Scalar.Fields
