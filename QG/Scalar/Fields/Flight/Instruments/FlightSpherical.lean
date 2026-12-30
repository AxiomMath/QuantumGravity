import QG.Scalar.Fields.Flight.Instruments.FlightSignedPrior
import QG.Scalar.Fields.Flight.Instruments.FlightSlope
import QG.Scalar.Fields.Flight.Instruments.FlightPhaseTransport
import QG.Scalar.Fields.Flight.Instruments.FlightFrame

/-! A common spherical calibration for the registered physical returns.
Both signs and adjoints retain the original vacuum and field. -/

noncomputable section
open Filter Set
open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null Boson Witness Recognition QG.Scalar.Laboratory QG.Approximation
open QG.Scalar.Integration QG.Scalar.Dynamics.Einstein QG.Scalar.Measurements.Stations
open private rotate_amplitude from QG.Scalar.Measurements.NullFaces.Charts.FacePastOrthogonalFlow

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3500000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

/-- One Haar-averaged character works simultaneously on the full
compact prior and signed time strip. On labels with vanishing spatial
mean the pairing vanishes identically at every scale. -/
theorem flight_registered_spherical {c : Constants} {r₀ cap horizon : ℝ}
    (D : RegisteredSlab c r₀ cap horizon) {P : WeightedAxes} {m : ℕ → ℕ}
    (F : FactorFamily (elementaryBoundary c)) (p : CutPlan F.finalLaws P m)
    (o : OperatingData completedHilbert)
    (orders : RegisteredCutOrders (D.final F p o))
    (low : NewtonLowSquare (D.factors F p o) completedSectors
      (Barriers.threshold c (D.e.bound * D.e.small)))
    (marks : ∀ U, Canonical.GoodFamily (D.background F p o) U →
      ExtractedMarks (D.field F p o) (D.background F p o) D.S
        (D.factors F p o) completedSectors U)
    {χ : Test} (hχ : Completion χ) {τ : ℝ} (hτ : 0 < τ) :
    let w := D.field F p o
    ∃ d > (0:ℝ), ∀ {b : ℝ} {u : Param}
      (B : SeedBox (D.background F p o) hχ b τ u) {δ : ℝ}, δ ≤ d → StationProbeBox B δ →
      let α := ↥(Metric.closedBall u B.r) × ↥(Icc (-τ) τ)
      ∀ K : ℕ → Set Amp, (∀ j, IsCompact (ampLp '' K j)) →
        (∀ j f, f ∈ K j → Amplitude f) →
        ∃ a : ℝ → α → Amp, (∀ l i, Amplitude (a l i)) ∧
          (∀ l i f, Amplitude f → flightSphericalPart f = 0 → pairAmp (a l i) f = 0) ∧
          (∀ l i (R : QG.Scalar.Binding.VacancyRotation) f, Amplitude f →
            pairAmp (a l i) (QG.Scalar.Laboratory.facePastRotateAmp R.val f) = pairAmp (a l i) f) ∧
          ∀ j (V : Set completedHilbert.E), IsCompact V → ∀ ε > (0:ℝ), ∀ᶠ l in atTop,
            ∀ i : α, ∀ f ∈ K j, ∀ v ∈ V,
              let z := B.z i.1.val
              let t := i.2.val
              let W := cis (-2*l*(pairAmp (a l i) f).im) •
                (faceFlight w z l t).pull (unitaryOp (w.W (dilate l f)))
              let R := unitaryOp ((D.final F p o).F.D ((D.S [(z,t)]).inverse f))
              ‖W v - R v‖ ≤ ε ∧ ‖W.adjoint v - R.adjoint v‖ ≤ ε := by
  intro w
  obtain ⟨d,hd,applyBox⟩ := flight_registered_prior D F p o orders low marks hχ hτ
  refine ⟨d,hd,?_⟩
  intro b u B δ hδ A α K hK hValid
  have hJ (j : ℕ) := flight_orbit (hK j) (hValid j)
  obtain ⟨hBound,hReturn⟩ := applyBox B hδ A
  obtain ⟨y,hy,_,hFit⟩ := hReturn (fun j => flightOrbit (K j))
    (fun j => (hJ j).1) (fun j => (hJ j).2.1)
  choose a ha hPair using fun l i => flight_mean (hy l i).2
  refine ⟨a,ha,?_,?_,?_⟩
  · intro l i f hf h0
    rw [hPair l i f hf,h0,inner_zero_right]
  · intro l i R f hf
    have he : flightSphericalPart (QG.Scalar.Laboratory.facePastRotateAmp R.val f) = flightSphericalPart f :=
      flight_mean_rotation hf R
    rw [hPair l i _ (rotate_amplitude _ hf),he,hPair l i f hf]
  intro j V hV ε hε
  obtain ⟨C,hC⟩ := hV.isBounded.exists_norm_le
  let r := ε / 2 / max C 1
  have hm : 0 < max C 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hr : 0 < r := div_pos (half_pos hε) hm
  have assigned : Assigned (D.final F p o) (D.factors F p o) :=
    (F.finalLaws.registeredAssignment p o (QG.Scalar.Integration.registeredFactors F p o) rfl rfl).1.2.2
  obtain ⟨η,hη,hSlope⟩ := flight_slope (x := D.final F p o) (A := lateShear c)
    (S := completedSectors) (B := whiteBasis) (D.field F p o) rfl rfl assigned hχ (hK j) (hValid j)
    (zero_le_one.trans D.greenPos) hr
  let v₀ := @Sectors.vac (D.final F p o).H completedSectors
  filter_upwards [hFit j V hV _ (half_pos hε),hFit j {v₀}
    isCompact_singleton η hη,eventually_gt_atTop (0:ℝ)] with l hOp hVac hl i f hf v hv
  obtain ⟨_,hz,_⟩ := B.raw i.1.val (B.covers i.1.property)
  have hTest (g : Amp) (hg : g ∈ flightOrbit (K j)) :=
    (hVac i g hg v₀ (mem_singleton _)).1
  have hDiff : |-2*l*(pairAmp (toAmp c (y l i)) f).im -
      -2*l*(⟪ampLp (toAmp c (y l i)), flightSphericalPart f⟫_ℂ).im| ≤ r := by
    refine hSlope hz hl i.2.val _ (hBound i) _ (hy l i).2 ?_ f hf
    intro g hg
    exact hTest g hg
  rw [← hPair l i f (hValid j f hf)] at hDiff
  have hStep := flight_phase_transport w (B.z i.1.val) l i.2.val f
    (unitaryOp ((D.final F p o).F.D ((D.S [(B.z i.1.val,i.2.val)]).inverse f))) v _ _
    hDiff (hOp i f ((hJ j).2.2 hf) v hv)
  have hCost : r * ‖v‖ + ε / 2 ≤ ε := by
    have h := mul_le_mul_of_nonneg_left ((hC v hv).trans (le_max_left C 1)) hr.le
    unfold r at h
    rw [div_mul_cancel₀ _ hm.ne'] at h
    exact (add_le_add_left h (ε / 2)).trans_eq (add_halves ε)
  exact ⟨hStep.1.trans hCost,hStep.2.trans hCost⟩

end QG.Scalar.Fields
