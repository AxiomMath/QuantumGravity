import QG.Scalar.BlackHoles.Microscopic.Partners.PartnerContact
import QG.Scalar.BlackHoles.Microscopic.Partners.GridPhaseTransport
import QG.Scalar.BlackHoles.Microscopic.Partners.VisitGridPhase
import QG.Scalar.BlackHoles.Microscopic.Partners.PhysicalWalk
import QG.Spectral.Continuous

/-! The physical rounded-energy event acts on the same spectator in
every charged partner-contact address. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical QG.Recognition
open scoped Classical InnerProductSpace ComplexConjugate Matrix Matrix.Norms.L2Operator

namespace QG.Scalar.Microscopic

open private boundedSmul from QG.Spectral.Continuous
open private gridAmplitude_valid gridForward_add from QG.Scalar.BlackHoles.Microscopic.Partners.VisitGridEnergy
open private gridPhase_adjoint from QG.Scalar.BlackHoles.Microscopic.Partners.VisitGridPhase
open private partnerBodyColumn from QG.Scalar.BlackHoles.Microscopic.Partners.PartnerBodySum

variable {c : Constants} {x : Realized c} {H : Harmonics} {F : Barrier}
variable {s : IdleLaw.Setting} {d : Mesh s} {g : Gates F d}
variable {μ : Measure Mat3} {D : PartnerFrame.Data s μ}

private theorem gridCoherentTotal (x : Realized c) :
    Total (fun f : QG.Boson.ValidAmp => x.F.expVec f) := by
  rw [totalSpan, QG.Boson.coherent_range]
  exact x.F.total

private theorem forward_neg_conj (t u : ℝ) :
    forward 1 (-t) u = conj (forward 1 t u) := by
  have h : forward 1 (-t) = star (forward 1 t) := by
    simp only [forwardWave, div_one, neg_neg, waveNeg, star_star]
  exact congrFun h u

private theorem partnerGridEnergy_body_phase (i : PartnerBodyIndex d D) (t : ℝ) (v : x.H.E) :
    (partnerGridEnergy x d D).bounded (forward 1 t) (partnerBodyColumn x d D i v) =
      forward 1 t (PartnerWalk.levelPrice d i.1) •
        partnerBodyColumn x d D i ((gridFieldEnergy x s).bounded (forward 1 t) v) := by
  let J := (partnerBodyColumn x d D i).toContinuousLinearMap
  let B := (gridFieldEnergy x s).bounded (forward 1 t)
  let A := (partnerGridEnergy x d D).bounded (forward 1 t)
  let z := forward 1 t (PartnerWalk.levelPrice d i.1)
  have h : A.comp J = z • (J.comp B) := by
    apply onTotal (gridCoherentTotal x)
    intro f
    change A (J (x.F.expVec f.val)) = z • J (B (x.F.expVec f.val))
    rw [show B (x.F.expVec f.val) = _ from gridFieldEnergy_exp x t f.property]
    exact gridSumEnergy_bounded x (s := s) (fun i : PartnerBodyIndex d D =>
      PartnerWalk.levelPrice d i.1) i f.val f.property t
  exact DFunLike.congr_fun h v

variable (Y : Walk x H g)

private abbrev gridVacuum := Y.slot.V PartnerWalk.vacuumWord

private abbrev gridFieldPhase (t : ℝ) := (gridFieldEnergy x s).bounded (forward 1 t)

private def gridSpectatorPhase (t : ℝ) : Op Y.slot.rem :=
  (gridVacuum Y).toContinuousLinearMap.adjoint.comp
    ((gridFieldPhase (x := x) (s := s) t).comp (gridVacuum Y).toContinuousLinearMap)

private theorem gridVacuum_phase
    (hP : ∀ t, Commute (projector (gridVacuum Y)) (gridFieldPhase (x := x) (s := s) t))
    (t : ℝ) (v : Y.slot.rem.E) :
    gridFieldPhase (s := s) t (gridVacuum Y v) = gridVacuum Y (gridSpectatorPhase Y t v) := by
  have h := DFunLike.congr_fun (hP t).eq (gridVacuum Y v)
  change gridVacuum Y (gridSpectatorPhase Y t v) =
    gridFieldPhase (s := s) t (gridVacuum Y ((gridVacuum Y).toContinuousLinearMap.adjoint (gridVacuum Y v))) at h
  rwa [adjointIso, eq_comm] at h

private theorem gridVacuum_adjoint_phase
    (hP : ∀ t, Commute (projector (gridVacuum Y)) (gridFieldPhase (x := x) (s := s) t))
    (t : ℝ) (v : x.H.E) :
    (gridVacuum Y).toContinuousLinearMap.adjoint (gridFieldPhase (s := s) t v) =
      gridSpectatorPhase Y t ((gridVacuum Y).toContinuousLinearMap.adjoint v) := by
  apply (gridVacuum Y).injective
  rw [← gridVacuum_phase Y hP]
  exact DFunLike.congr_fun (hP t).eq v

private theorem gridSlot_phase (hs : 0 < spacing s)
    (hP : ∀ t, Commute (projector (gridVacuum Y)) (gridFieldPhase (x := x) (s := s) t))
    (ν : PartnerWalk.Occupation) (t : ℝ) (v : Y.slot.rem.E) :
    gridFieldPhase (s := s) t (Y.slot.V ν v) =
      forward 1 t (IdleLaw.mass s (index ν.val)) • Y.slot.V ν (gridSpectatorPhase Y t v) := by
  let u := gridSpectatorPhase Y t v
  let z := forward 1 t (IdleLaw.mass s (index ν.val))
  apply eqByTotal (gridCoherentTotal x)
  intro f
  change ⟪x.F.expVec f.val, gridFieldPhase (s := s) t (Y.slot.V ν v)⟫_ℂ =
    ⟪x.F.expVec f.val, z • Y.slot.V ν u⟫_ℂ
  rw [← inner_conj_symm, ← inner_conj_symm (x.F.expVec f.val)]
  congr 1
  rw [← ContinuousLinearMap.adjoint_inner_right, gridPhase_adjoint, gridFieldEnergy_exp x (-t) f.property,
    Y.allocation ν _ (gridAmplitude_valid (c := c) (s := s) (-t) f.property),
    gridInsertions d hs H, ← gridFieldEnergy_exp x (-t) f.property,
    ← ContinuousLinearMap.adjoint_inner_left, gridPhase_adjoint, neg_neg]
  change forward 1 (-t) (IdleLaw.mass s (index ν.val)) * insertions c H d f.val ν.val *
    ⟪gridFieldPhase (s := s) t (gridVacuum Y v), x.F.expVec f.val⟫_ℂ =
      ⟪z • Y.slot.V ν u, x.F.expVec f.val⟫_ℂ
  rw [gridVacuum_phase Y hP, inner_smul_left, Y.allocation ν _ f.property,
    forward_neg_conj, mul_assoc]
  rfl

variable (p : ℝ)

private def shiftedGridEnergy : Spectrum x.H :=
  (marginal (gridFieldEnergy x s) (q := (· + p)) (measurable_id.add measurable_const)).spectral

private theorem shiftedGridEnergy_phase (t : ℝ) (v : x.H.E) :
    (shiftedGridEnergy (x := x) (s := s) p).bounded (forward 1 t) v =
      forward 1 t p • gridFieldPhase (x := x) (s := s) t v := by
  rw [shiftedGridEnergy, marginalBounded _ _ (forwardBB 1 t)]
  have h : forward 1 t ∘ (· + p) = forward 1 t p • forward 1 t := by
    funext u
    exact (gridForward_add t u p).trans (mul_comm _ _)
  rw [h, boundedSmul _ _ (forwardBB 1 t)]

/-- A single spectator cut, translated by the charged address price. -/
def partnerGridCut (A : Set ℝ) : Op Y.slot.rem :=
  let V := (gridVacuum Y).toContinuousLinearMap
  V.adjoint.comp (((gridFieldEnergy x s).P ((· + p) ⁻¹' A)).comp V)

variable {p}

theorem partnerGridSpectatorCut (hs : 0 < spacing s)
    (hP : ∀ t, Commute (projector (gridVacuum Y)) (gridFieldPhase (x := x) (s := s) t)) :
    PartnerSpectatorCut Y (partnerGridEnergy x d D) (partnerGridCut Y) := by
  intro i A hA v
  let V := (gridVacuum Y).toContinuousLinearMap
  let J := (partnerSlotColumn Y i).toContinuousLinearMap
  let L := J.comp V.adjoint
  let price := (partnerSlotAddress i).price
  have hh (t : ℝ) (w : x.H.E) :
      L ((shiftedGridEnergy (x := x) (s := s) price).bounded (forward 1 t) w) =
        (partnerGridEnergy x d D).bounded (forward 1 t) (L w) := by
    rw [shiftedGridEnergy_phase, map_smul]
    change forward 1 t price • partnerSlotColumn Y i
      (V.adjoint (gridFieldPhase (s := s) t w)) =
      (partnerGridEnergy x d D).bounded (forward 1 t) (partnerSlotColumn Y i (V.adjoint w))
    rw [gridVacuum_adjoint_phase Y hP]
    unfold partnerSlotColumn
    change forward 1 t price • partnerBodyColumn x d D i.1 (Y.slot.V i.2
      (gridSpectatorPhase Y t (V.adjoint w))) =
      (partnerGridEnergy x d D).bounded (forward 1 t)
        (partnerBodyColumn x d D i.1 (Y.slot.V i.2 (V.adjoint w)))
    rw [partnerGridEnergy_body_phase, gridSlot_phase Y hs hP, map_smul, smul_smul]
    rw [show price = PartnerWalk.levelPrice d i.1.1 + IdleLaw.mass s (index i.2.val) from rfl,
      gridForward_add]
  have he := gridPhaseTransport (shiftedGridEnergy (x := x) (s := s) price)
    (partnerGridEnergy x d D) L hh hA (gridVacuum Y v)
  change partnerSlotColumn Y i (partnerGridCut Y price A v) =
      (partnerGridEnergy x d D).P A (partnerSlotColumn Y i (V.adjoint (gridVacuum Y v))) at he
  rwa [adjointIso, eq_comm] at he

/-- The exact rounded energy and both directions of the symmetric
contact on the same physical stationary slot. -/
def physicalPartnerContact (hs : 0 < spacing s)
    (decay : ∀ m > 0, Tendsto (fun n : ℕ => ‖visitVacuumMatrix d g m ^ n‖) atTop (nhds 0))
    (M : PartnerContactMatrix d D) :
    PartnerWalk.Contact (physicalWalk x H d hs g decay) (partnerBody x d D) (partnerGridEnergy x d D) :=
  partnerContact _ M _ _ (partnerGridSpectatorCut _ hs (gridField_vacuum_projector x d hs H))

end QG.Scalar.Microscopic
