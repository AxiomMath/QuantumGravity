import QG.Scalar.Measurements.NullFaces.Operators.FaceProjectedGreenRows
import QG.Scalar.Measurements.NullFaces.Flux.FaceWardDensity

/-! Closedness extends the rotated Ward range to completed profiles. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Boson QG.Canonical.Null
open scoped Topology

namespace QG.Scalar.Measurements.Stations

open QG.Scalar.Laboratory

set_option autoImplicit false

/-- A closed real submodule containing every complete Ward source image
contains the rotated physical inverse amplitude of every completed profile. -/
theorem stationWardClosure {c : Constants} {x : Realized c}
    {e : QG.Canonical.Background x} {b C : ℝ} {z : Label} {D : Diamond e b z}
    {H : Harmonics} {positive : Bool} (V : Inverse H D positive C)
    (ζ : ℂ) (N : Submodule ℝ FaceOneBody) (hN : IsClosed (N : Set FaceOneBody))
    (hSource : ∀ J (hJ : completeIn D J),
      ζ • faceOneBodyOfAmp (V.f (V.read J)) (V.norm _ (V.trace J hJ).1.1).1 ∈ N) :
    ∀ F (hF : completed D.B F), ζ • faceOneBodyOfAmp (V.f F) (V.norm F hF).1 ∈ N := by
  intro F hF
  obtain ⟨J, hJ, hApprox⟩ := wardImage_dense V hF
  have hValid (n : ℕ) := (V.norm _ (V.trace (J n) (hJ n)).1.1).1
  have hLp := (ampLp_tendsto hValid (V.norm F hF).1).mpr hApprox.2.2
  have hLimit : Tendsto
      (fun n => ζ • faceOneBodyOfAmp (V.f (V.read (J n))) (hValid n)) atTop
      (𝓝 (ζ • faceOneBodyOfAmp (V.f F) (V.norm F hF).1)) := by
    apply tendsto_subtype_rng.mpr
    change Tendsto (fun n => ζ • ampLp (V.f (V.read (J n)))) atTop
      (𝓝 (ζ • ampLp (V.f F)))
    exact hLp.const_smul ζ
  exact hN.mem_of_tendsto hLimit (Eventually.of_forall fun n => hSource (J n) (hJ n))

end QG.Scalar.Measurements.Stations
