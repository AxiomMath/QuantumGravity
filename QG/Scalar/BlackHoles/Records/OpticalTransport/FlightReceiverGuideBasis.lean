import QG.Scalar.BlackHoles.Records.OpticalTransport.Detuned
import QG.Scalar.BlackHoles.Records.OpticalTransport.FlightFreshGuideInputs

/-! Positive-band closure for every mode of the actual receiver list. -/

noncomputable section
open Set
open scoped Classical

namespace QG.Scalar.Records

open ScalarModel ScalarModel.BH ScalarModel.BH.Driven ScalarModel.RecordTape
open QG.Canonical.GuideOffset (Mode)

variable {F : Barrier} {d : Mesh} {R : ℝ} {s₀ : ℕ} {t : Schedule F d R s₀}
variable {L : Route t} {P : Tape}

/-- Smooth positive momentum support is preserved by the finite guide span. -/
theorem guideList_positiveBand (hR : 0 < R) (hgap : 1 < guideWidth d R * gap d R)
    (u : t.Port) (q : ℝ) {f : Wave} (hf : f ∈ guideList L u q) : positiveBand f := by
  unfold guideList at hf
  induction hf using Submodule.span_induction with
  | mem g hg =>
      obtain ⟨n, _, rfl⟩ := hg
      exact detuned_positiveBand L hR hgap u q n
  | zero => exact ⟨fun _ => contDiff_const, HasCompactSupport.zero, by simp⟩
  | add g h _ _ hg hh =>
      exact ⟨fun m => (hg.1 m).add (hh.1 m), hg.2.1.add hh.2.1,
        (tsupport_add _ _).trans (union_subset hg.2.2 hh.2.2)⟩
  | smul z g _ hg =>
      exact ⟨fun m => (hg.1 m).const_smul z, hg.2.1.smul_left,
        (tsupport_smul_subset_right (fun _ : ℝ => z) g).trans hg.2.2⟩

/-- Use the receiver's actual basis at its supplied date, including its
detuned zeroth mode and every orthogonal mode of the retained list. -/
theorem flightReceiverGuideMode (D : Receiver t L P) (hR : 0 < R)
    (hgap : 1 < guideWidth d R * gap d R) (u : t.Port) (q : ℝ) :
    (∀ m, positiveBand (D.G u m q)) ∧
    (∀ m n, waveGram (D.G u m q) (D.G u n q) = if m = n then 1 else 0) ∧
    D.G u 0 q = detuned L u q 0 := by
  refine ⟨?_, (D.basis u q).2⟩
  intro m
  apply guideList_positiveBand hR hgap u q
  rw [← (D.basis u q).1]
  exact Submodule.subset_span ⟨m, rfl⟩


end QG.Scalar.Records
