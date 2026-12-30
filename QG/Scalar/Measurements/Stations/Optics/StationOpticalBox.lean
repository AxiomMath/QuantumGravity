import QG.Scalar.Measurements.Stations.Optics.StationOpticalTerms
import QG.Scalar.Measurements.Stations.Optics.StationOpticalCoefficients
import QG.Scalar.Measurements.Stations.Optics.PrescribedSeed

/-! The joint optical coefficients on the registered seed box. -/

noncomputable section

open Set QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped ContDiff

namespace QG.Scalar.Measurements.Stations

open private singletonPsi singletonLapse singletonShift from QG.Scalar.Measurements.NullFaces.Charts.FacePastSphericalTube

set_option autoImplicit false

theorem StationOpticalDomain.coefficients {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {χ : Test} {τ ε : ℝ} {O : Set Param} {F : Param × QuotientPoint → QuotientPoint}
    (A : StationOpticalDomain e χ τ ε O F) {b : ℝ} {hχ : Completion χ} {p : Param}
    (B : SeedBox e hχ b τ p) :
    let U := (O ∩ B.V) ×ˢ stationOpticalSquare ε
    ∃ u v : Param × QuotientPoint → ℝ, ContDiffOn ℝ ∞ u U ∧ ContDiffOn ℝ ∞ v U ∧
      (∀ a ∈ U, 0 < 1+a.2.2^2*u a) ∧
      ∀ θ ∈ O ∩ B.V, stationOpticalEquation e (B.z θ) ε
        (fun a => F (θ,a)) (fun a => u (θ,a)) (fun a => v (θ,a)) := by
  intro U
  have hSub : U ⊆ O ×ˢ stationOpticalSquare ε := fun _ ha => ⟨ha.1.1,ha.2⟩
  have hΨ : ContDiffOn ℝ ∞ (fun a => singletonPsi e (B.z a.1) (F a)) U :=
    (A.conformal.mono hSub).congr (fun a ha => by rw [B.label a.1 ha.1.2])
  have hα : ContDiffOn ℝ ∞ (fun a => singletonLapse e (B.z a.1) (F a)) U :=
    (A.lapse.mono hSub).congr (fun a ha => by rw [B.label a.1 ha.1.2])
  have hSlice (θ : Param) (hθ : θ ∈ O ∩ B.V) :
      Nonempty (StationOpticalSlice τ ε (singletonPsi e (B.z θ)) (singletonLapse e (B.z θ))
        (seedUpper_speed (singletonPsi e (B.z θ)) (singletonLapse e (B.z θ))
          (singletonShift e (B.z θ))) (fun a => F (θ,a))) := by
    rw [B.label θ hθ.2]
    exact A.slice θ hθ.1
  obtain ⟨u,v,hu,hv,hUV⟩ := stationOpticalCoefficients (D := B.D) (F := F)
    (A.opened.inter B.opened) A.width
    (fun θ _ => by
      obtain ⟨S,_⟩ := B.spherical θ
      exact ⟨S⟩)
    (A.smooth.mono hSub) hΨ hα
    (by
      intro a ha
      obtain ⟨S⟩ := hSlice a.1 ha.1
      rw [B.slab]
      exact S.date _ (S.image a.2 ha.2))
    (by
      intro a ha
      obtain ⟨S⟩ := hSlice a.1 ha.1
      exact S.reflect a.2 ha.2)
    (by
      intro a ha hPos
      obtain ⟨S⟩ := hSlice a.1 ha.1
      exact S.radius a.2 ha.2 hPos)
    (by
      intro a ha
      obtain ⟨S⟩ := hSlice a.1 ha.1
      exact S.jets a.2 ha.2)
  refine ⟨u,v,hu,hv,fun a ha => (hUV a ha).1,?_⟩
  intro θ hθ a ha hPos
  exact (hUV (θ,a) ⟨hθ,ha⟩).2 hPos

end QG.Scalar.Measurements.Stations
