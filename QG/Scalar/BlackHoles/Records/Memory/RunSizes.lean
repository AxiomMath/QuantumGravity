import QG.Canonical.BlackHoles.Driven
import QG.Scalar.BlackHoles.Records.Memory.Occupied
import QG.Scalar.BlackHoles.Records.Memory.Stability

/-! One common output on the actual powered run, with the failure labels retained. -/

noncomputable section
open scoped Classical InnerProductSpace
namespace QG.Scalar.Records
open ScalarModel ScalarModel.BH ScalarModel.RecordTape Witness Recognition
open ScalarModel.BH.Driven (Mesh)
open Canonical.BH.Driven

variable {c : Constants} {x : Realized c} {w : ScalarModel.Field x} {J : ℝ}
variable {F : Barrier} {f : Factors x} {B : Canonical.BH.System w f J F}
variable {i : Bool} {R : ℝ} {b : Radius} {d : Mesh} {p : Body.Calibration b}
variable {M : Body.Assignment f p} {A : Canonical.BH.Occupation B} {h : R ≥ A.first}
variable {ε δ C : ℝ} {Q : Plan M A i h d ε C δ} {r : Q.Settings}
variable (V : Run Q r)

theorem run_occupied {ρ : State Letters} {τ : State Q.tape.H}
    (hτ : Reduced V.read.record.pull ρ τ) (B : Q.tape.Part) :
    τ.read (V.occupiedEffect B) = 1 := by
  rw [hτ,V.recordOccupied,readOne]

/-- Each input uses a single final density, simultaneously for all subsets. -/
theorem run_sizes (ρ : State Letters) :
    ∃ τ, Reduced V.read.record.pull ρ τ ∧ ∀ B : Q.tape.Part, ∃ s t,
      V.read.d.size τ B s ∧ V.read.d.size V.read.blank B t ∧
      s ≤ Real.log (V.occupiedLabels B).card ∧ t ≤ Real.log (V.occupiedLabels B).card ∧
      (V.occupiedLabels B).card ≤ (B.card + (V.oldReceipt.cap+Q.start)).choose
        (V.oldReceipt.cap+Q.start) + (V.occupiedRead.flags B).card := by
  obtain ⟨τ,hτ⟩ := channelState V.read.record ρ
  have ht : Reduced V.read.record.pull ρ τ := fun T => (hτ T).symm
  refine ⟨τ,ht,fun B => ?_⟩
  obtain ⟨s,hs,hu⟩ := occupied_size V.occupiedRead.coords (V.occupiedLabels B) (run_occupied V ht B)
  obtain ⟨t,hb,hv⟩ := occupied_size V.occupiedRead.coords (V.occupiedLabels B) (V.blankOccupied B)
  exact ⟨s,t,hs,hb,hu,hv,V.occupiedRank B⟩

theorem run_sizes_near {ρ : State Letters} {τ : State Q.tape.H}
    (hτ : Reduced V.read.record.pull ρ τ) {σ : State Q.tape.H}
    (hσ : ∀ B, σ.read (V.occupiedEffect B) = 1)
    {η : ℝ} (hd : predual τ σ ≤ η) (hη : η ≤ 1) (B : Q.tape.Part) :
    ∃ s t, V.read.d.size τ B s ∧ V.read.d.size σ B t ∧
      |s-t| ≤ η * (2 + Real.log (V.occupiedLabels B).card - Real.log η) := by
  have hc := run_occupied V hτ B
  obtain ⟨s,hs,_⟩ := occupied_size V.occupiedRead.coords (V.occupiedLabels B) hc
  obtain ⟨t,ht,_⟩ := occupied_size V.occupiedRead.coords (V.occupiedLabels B) (hσ B)
  exact ⟨s,t,hs,ht,occupied_continuity V.occupiedRead.coords (V.occupiedLabels B) hc
    (hσ B) hs ht hd hη⟩

end QG.Scalar.Records
