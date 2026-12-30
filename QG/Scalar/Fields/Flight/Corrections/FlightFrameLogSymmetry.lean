import QG.Scalar.Fields.Flight.Corrections.FlightFrameLogAction
import QG.Scalar.Fields.Flight.Corrections.FlightFrameCorrection

noncomputable section

open Filter MeasureTheory Set
open scoped Topology InnerProductSpace FourierTransform ContDiff ENNReal ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Geometry

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace

theorem flight_frame_log_symmetry {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {I : Set E} (hI : IsOpen I) {p : E → Function3} (hp : FlightFrameCoefficient I p)
    {t : E} (ht : t ∈ I) :
    (∃ A : FrameOp, FlightFrameLogKernel (p t) A) ∧
    ∀ A : FrameOp, FlightFrameLogKernel (p t) A →
      (∀ u v, (⟪u,A v⟫_ℂ).im = (⟪v,A u⟫_ℂ).im) ∧
      (∀ u, A (Complex.I • u) = -Complex.I • A u) := by
  obtain ⟨P, hP⟩ := flight_frame_diagonal_map
  obtain ⟨u, _, hRep⟩ := hp.uniform hI
  refine ⟨⟨P (u t), ?_⟩, ?_⟩
  · intro d hd he
    apply hP _ _ hd
    intro i z _
    rw [(hRep t ht).1 z]
    exact he i z
  · intro A hA
    classical
    let K : Set E := {t}
    have htK : t ∈ K := mem_singleton t
    have hKI : K ⊆ I := singleton_subset_iff.mpr ht
    have hSpec (i : Component) : ∃ D ≥ (0 : ℝ), ∃ d : Space3 → ℂ,
        Measurable d ∧ Integrable d ∧
        (∀ z, radialAngularInverse d z = ((flightFrameScale i * p t z : ℝ) : ℂ)) ∧
        Integrable (fun k => ‖d k‖) ∧ lpNorm (fun k => ‖d k‖) 1 volume ≤ D := by
      have hCoeff : FlightFrameCoefficient I (flightFrameScale i • p) :=
        hp.scale (flightFrameScale i)
      obtain ⟨D, hD, hMom⟩ := hCoeff.moments hI isCompact_singleton hKI 0
      obtain ⟨d, hd, hi, he, hn⟩ := hMom t htK
      refine ⟨D, hD, d, hd, hi, he, ?_⟩
      simpa only [pow_zero, one_mul] using hn
    choose D hD d hd hi he hn using hSpec
    let M := ∑ i, D i
    have hM : 0 ≤ M := Finset.sum_nonneg fun i _ => hD i
    have hGraph (i : Component) (j : ℕ) (_ : j ≤ 8) :
        let f := fun k : Space3 => (1 + 0 * ‖k‖)^j * ‖d i k‖
        Integrable f ∧ lpNorm f 1 volume ≤ M := by
      simp only [zero_mul, add_zero, one_pow, one_mul]
      have hiM : D i ≤ M := Finset.single_le_sum (fun a _ => hD a) (Finset.mem_univ i)
      exact ⟨(hn i).1, (hn i).2.trans hiM⟩
    obtain ⟨B, hB, hPart, hFactor⟩ := flight_frame_compression le_rfl hM d hd hi hGraph
    have hKernel := hA d (fun i => ⟨hd i, hi i⟩) he
    have hAB : A = B := by
      apply ContinuousLinearMap.ext
      intro w
      apply Subtype.ext
      apply frameRep_ext
      filter_upwards [hKernel w, hB w] with k ha hb
      exact ha.trans hb.symm
    obtain ⟨C, hC, hSym, hAnti, _, _⟩ :=
      flight_frame_correction B B hFactor.1 hFactor.2.1 hFactor.2.2.1
    have hPC : flightFramePart (B, B) = C := ContinuousLinearMap.ext fun w => (hC w).symm
    rw [hAB.trans (hPart.symm.trans hPC)]
    exact ⟨hSym, hAnti⟩

end QG.Scalar.Fields
