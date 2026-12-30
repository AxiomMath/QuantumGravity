import QG.Scalar.Laboratory.Communication.Apertures.BandLocal
import QG.Scalar.Fields.Operators.Ladders
import QG.Scalar.Fields.Operators.MixedShift
import QG.Scalar.Laboratory.Controls.LabJointPilots

/-! The installed corrected working axes supply a full working-frame
decomposition and the native physical dials on those exact axes. -/

noncomputable section
open MeasureTheory
open scoped Classical

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel Boson Canonical.InstalledSupply
open ScalarModel.Lab (Pilot Dials)
open private corrected_vanish from QG.Scalar.Fields.Operators.MixedShift

/-- Every installed frame supplies its corrected working axes as a full
oscillator frame supported in the low region. Its physical dials are
available on each pilot of that same frame. -/
theorem installed_working_frame_exists {c : Constants} {x : Realized c}
    {w : Field x} {ι : Type} [Fintype ι] {A : OscFrame w ι} {j m order : ℕ} {ε : ℝ}
    {U : Canonical.Timing.StockBand A j ε} {F : Canonical.Spares.Frame U.D m}
    (σ : Shear c) (S : Sectors x.H) (β : WhiteBasis) (hx : x.θ.boundary = σ.boundary S β)
    (P : Frame U F order) :
    ∃ A' : OscFrame w ι,
      A'.q = (fun i => P.q (.inl i)) ∧ A'.p = (fun i => P.p (.inl i)) ∧
      (∀ i, ∀ᵐ k ∂volume, k ∉ lowRegion x → A'.q i k = 0) ∧
      (∀ i, ∀ᵐ k ∂volume, k ∉ lowRegion x → A'.p i k = 0) ∧
      ∀ L : Pilot ι, Nonempty (Dials A' L) := by
  let q (i : ι) := P.q (.inl i)
  let p (i : ι) := P.p (.inl i)
  have hShift : Shift q p := by
    refine ⟨fun i => P.skew.1 (.inl (.inl i)), fun i l => ?_⟩
    simpa only [Sum.elim_inl, Sum.inl.injEq, q, p] using
      P.skew.2 (.inl (.inl i)) (.inl (.inl l))
  obtain ⟨D, hD⟩ := Fields.physical_ladders σ S β hx w hShift
  let A' : OscFrame w ι := ⟨D, q, p, hShift, hD⟩
  have hLow (f : Amp) (hf : f ∈ Set.range (Sum.elim P.q (modeQ ∘ P.clock)) ∪
      Set.range (Sum.elim P.p (modeP ∘ P.clock))) :
      ∀ᵐ k ∂volume, k ∉ lowRegion x → f k = 0 :=
    (corrected_vanish P.cutoff.2.2.2 P.corrected f hf).mono fun k hk h => hk (not_lt.mp h)
  refine ⟨A', rfl, rfl, fun i => hLow _ (Or.inl ⟨.inl (.inl i), rfl⟩),
    fun i => hLow _ (Or.inr ⟨.inl (.inl i), rfl⟩), fun pilot => ?_⟩
  obtain ⟨M, _⟩ := QG.Scalar.Laboratory.labJointPilotMeters_exists σ S β hx A' pilot
  exact ⟨M.physical⟩

end QG.Scalar.Measurements.Laboratory
