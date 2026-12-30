import QG.Scalar.BlackHoles.Microscopic.Partners.PartnerBodySum
import QG.Scalar.BlackHoles.Microscopic.Residence.StationaryReached
import QG.Scalar.BlackHoles.Microscopic.Partners.VisitGridEnergy
import QG.Scalar.BlackHoles.Microscopic.Partners.Walk

/-! Augmented rounded energy on the canonical body sum. -/

noncomputable section

open MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical
open scoped Classical

namespace QG.Scalar.Microscopic

variable {c : Constants} (x : Realized c) {s : IdleLaw.Setting} (d : Mesh s)
variable {μ : Measure Mat3} (D : PartnerFrame.Data s μ)

/-- The spectral price includes the reserve precisely on the body
summands above threshold. The original field uses the same rounded
one-particle energies as the ordinary walk. -/
def partnerGridEnergy : Spectrum (partnerBodyHilbert x d D) :=
  gridSumEnergy x (s := s) (fun i : PartnerBodyIndex d D => PartnerWalk.levelPrice d i.1)

theorem partnerGridEnergy_column (m : ℕ) (j : Fin (dimension d m)) (a : Option D.Index)
    (f : Amp) (hf : Amplitude f) (t : ℝ) :
    (partnerGridEnergy x d D).bounded (forward 1 t)
        (partnerBody x d D m j a (x.F.expVec f)) =
      forward 1 t (PartnerWalk.levelPrice d m) •
        partnerBody x d D m j a (x.F.expVec (gridAmplitude c s t f)) := by
  by_cases ha : PartnerWalk.legal s m a
  · simp only [partnerBody, dite_eq_left ha]
    exact gridSumEnergy_bounded x (s := s)
      (fun i : PartnerBodyIndex d D => PartnerWalk.levelPrice d i.1) ⟨m,j,⟨a,ha⟩⟩ f hf t
  · simp [partnerBody_invalid x d D m j a ha]

variable {d} {x} {D} {H : Harmonics} {F : Barrier} {g : Gates F d}

private theorem mass_index_add (ν τ : IdleLaw.Word) :
    IdleLaw.mass s (index (ν + τ)) = IdleLaw.mass s (index ν) + IdleLaw.mass s (index τ) := by
  rw [index_add]
  simp [IdleLaw.mass, add_mul]

/-- On a crossing edge the exact price of each inserted partner word
replaces the reserve carried by the source body. -/
theorem partnerCrossing_charge (P : PartnerPorts.Data x H F d D)
    {m : ℕ} (j : Fin (dimension d m)) (e : PartnerWalk.Edge d)
    (he : PartnerWalk.crossing s m e.level)
    (hC : g.C e.address (m,j.val,0) ≠ 0)
    (τ : IdleLaw.Word) (hτ : τ ∈ P.usedWords) :
    PartnerWalk.levelPrice d e.level + IdleLaw.mass s (index (e.word.val + τ)) =
      PartnerWalk.levelPrice d m := by
  have h := (stationaryTransition_of_coefficient j e.row hC)
  have hb := (stationaryTransition_charge h.1).1
  have hdebit : e.level + index e.word.val = m := by
    have ht : e.level = m - index e.word.val := h.2
    omega
  have hm : IdleLaw.mass s e.level + IdleLaw.mass s (index e.word.val) = IdleLaw.mass s m := by
    rw [← hdebit]
    simp [IdleLaw.mass, add_mul]
  rw [mass_index_add, P.price τ hτ, PartnerWalk.levelPrice, PartnerWalk.levelPrice,
    ite_eq_right (not_lt.mpr he.2), ite_eq_left he.1, add_zero, ← add_assoc, hm]

/-- For a noncrossing lowering from a vacuum input the carried reserve
is unchanged and the ordinary debit accounts for the entire change. -/
theorem partnerNoncrossing_charge (hs : 0 < spacing s)
    {m : ℕ} (j : Fin (dimension d m)) (e : PartnerWalk.Edge d)
    (he : ¬PartnerWalk.crossing s m e.level)
    (hC : g.C e.address (m,j.val,0) ≠ 0) :
    PartnerWalk.levelPrice d e.level + IdleLaw.mass s (index e.word.val) =
      PartnerWalk.levelPrice d m := by
  have h := (stationaryTransition_of_coefficient j e.row hC)
  have hb := (stationaryTransition_charge h.1).1
  have hdebit : e.level + index e.word.val = m := by
    have ht : e.level = m - index e.word.val := h.2
    omega
  have hm : IdleLaw.mass s e.level + IdleLaw.mass s (index e.word.val) = IdleLaw.mass s m := by
    rw [← hdebit]
    simp [IdleLaw.mass, add_mul]
  have hle : IdleLaw.mass s e.level ≤ IdleLaw.mass s m := by
    rw [← hm]
    have hp : 0 ≤ IdleLaw.mass s (index e.word.val) := by unfold IdleLaw.mass; positivity
    linarith
  have hiff : (threshold s < IdleLaw.mass s e.level) ↔ (threshold s < IdleLaw.mass s m) :=
    ⟨fun h => h.trans_le hle, fun h => lt_of_not_ge (fun hn => he ⟨h,hn⟩)⟩
  simp only [PartnerWalk.levelPrice, hiff]
  linarith

end QG.Scalar.Microscopic
