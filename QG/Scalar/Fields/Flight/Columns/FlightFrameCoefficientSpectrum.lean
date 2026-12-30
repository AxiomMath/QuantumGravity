import QG.Scalar.Fields.Flight.Columns.FlightFrameCoefficientWord
import QG.Scalar.Fields.Flight.Time.FlightFrameSpectrum
import QG.Scalar.Fields.Flight.Columns.FlightFrameJets

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Canonical Canonical.BH.RegularFlow QG.Geometry QG.Scalar.Geometry
open QG.Scalar.Geometry.Dirichlet

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

open scoped ContDiff BoundedContinuousFunction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {I : Set E}
  {f g : E → Function3}

theorem FlightFrameCoefficient.spectrum (hf : FlightFrameCoefficient I f) (hI : IsOpen I)
    {K : Set E} (hK : IsCompact K) (hKI : K ⊆ I) {b : ℝ} (hb : 0 ≤ b) :
    ∃ D ≥ (0:ℝ), ∀ t ∈ K, ∃ d : Space3 → ℂ, Measurable d ∧ Integrable d ∧
      (∀ x, radialAngularInverse d x = (f t x : ℂ)) ∧
      ∀ j : ℕ, j ≤ 8 →
        let h := fun k : Space3 => (1+b*‖k‖)^j * ‖d k‖
        Integrable h ∧ lpNorm h 1 volume ≤ D := by
  have hWords (l : List Axis) :
      ∃ u : E → ScalarCompletion 2, ContinuousOn u K ∧ ∀ t ∈ K,
        spatialDerivative (f t) l = ⇑(scalarDerivativeBCF [] (by simp) (u t)) := by
    obtain ⟨u, hu, he⟩ := (hf.word hI l).strong
    exact ⟨u, hu.continuousOn.mono hKI, fun t ht => he t (hKI ht)⟩
  obtain ⟨B, hB, hJets⟩ := flight_frame_jets hK hWords
  obtain ⟨D, hD, hSpectrum⟩ := flight_frame_spectrum hb hB
  obtain ⟨u, _, he⟩ := hf.strong
  refine ⟨D, hD, fun t ht => ?_⟩
  have htI := hKI ht
  have hSmooth : ContDiff ℝ ∞ (f t) :=
    contDiffOn_univ.mp (hf.smooth.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun x hx => show (t, x) ∈ I ×ˢ univ from ⟨htI, hx⟩))
  have hEnd : Tendsto (f t) (Bornology.cobounded Space3) (𝓝 0) := by
    rw [he t htI]
    exact scalarValue_tendsto (u t)
  exact hSpectrum (hSmooth.of_le (by simp)) hEnd
    (fun i => ⟨fun n => partialD_smooth (hSmooth.of_le (by simp)) i,
      fun l hl => (hJets t ht i l hl).2.1⟩)
    (fun i l hl => (hJets t ht i l hl).2.2)

end QG.Scalar.Fields
