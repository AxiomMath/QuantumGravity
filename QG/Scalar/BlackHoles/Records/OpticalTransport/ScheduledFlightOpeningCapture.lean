import QG.Scalar.BlackHoles.Records.OpticalTransport.FlightOpeningGraph
import QG.Scalar.BlackHoles.Records.OpticalTransport.ScheduledFlightPulses

/-! Capture by the particular openings used in the scheduled pulse actions. -/

noncomputable section
open Filter MeasureTheory Set

namespace QG.Scalar.Records

open ScalarModel ScalarModel.Null ScalarModel.BH ScalarModel.BH.Driven ScalarModel.RecordTape Recognition Witness
open QG.Canonical.BH.Driven QG.Canonical.RelayBank

/-- The same rapid graph bound holds for the `launch` and `read` fields
used in `scheduledLaunchPulse_action` and `scheduledReadPulse_action`.
The fixed power `s = 0` includes the Lebesgue L² capture of the full
transported spectrum, and `s = 1` gives the first frequency graph. -/
theorem eventually_scheduledFlight_opening_graph (d : Mesh) (U : Refinement)
    (B M : ℝ) (s : ℕ) :
    ∃ C ≥ 0, ∀ᶠ R : ℝ in atTop,
      ∀ {F : Barrier} {s₀ : ℕ} (t : Schedule F d R s₀)
        (hR : 0 < R) (hgap : gap d R ≤ bandwidth R)
        (optics : Optics (drivenAperture d hR hgap)), massLevel d R s₀ ≤ B * R →
        let L := drivenRoute t U hR optics
        ∀ {c : Constants} {x : Realized c} {E : Base x d R} {T : Ports E t}
          {Y : Engine E} {P : Tape} {D : Receiver t L P} {Z : PortBank T}
          {V : Lines Y D} {counter : Spectrum V.other} {digit : ℕ → V.other.E}
          {J : Registers Z V counter digit} {H : Harmonics} {δ : ℝ}
          {guide : t.Port → ℝ → ℕ → V.guides.E} (A : ScheduledFlightOpenings L J H δ guide)
          (u : t.Port) (q : ℝ),
          let hf := packet_positiveBand L hR u q
          (∀ hq : q ∈ Icc (relayLaunchFirst t u) (portTime t u),
            let e := opticalOpeningGraphError (A.launch u q hq) hR (L.m q) hf s
            Integrable (fun p => ‖e p‖^2) ∧ (∫ p, ‖e p‖^2) ≤ C * R ^ (-M)) ∧
          (∀ hq : q ∈ Icc (relayReadFirst L u) (L.recv u),
            let e := opticalOpeningGraphError (A.read u q hq) hR (L.m q) hf s
            Integrable (fun p => ‖e p‖^2) ∧ (∫ p, ‖e p‖^2) ≤ C * R ^ (-M)) := by
  obtain ⟨C, hC, h⟩ := eventually_drivenFlight_opening_graph d U B M s
  refine ⟨C, hC, ?_⟩
  filter_upwards [h] with R h
  intro F s₀ t hR hgap optics hmass
  dsimp only
  intro c x E T Y P D Z V counter digit J H δ guide A u q
  exact ⟨fun hq => h t hR hgap optics hmass u q 1 (Or.inl ⟨rfl, hq⟩) (A.launch u q hq),
    fun hq => h t hR hgap optics hmass u q 4 (Or.inr ⟨rfl, hq⟩) (A.read u q hq)⟩

end QG.Scalar.Records
