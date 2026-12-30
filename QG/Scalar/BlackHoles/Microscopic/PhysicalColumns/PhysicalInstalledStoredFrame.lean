import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalHighBodyInstalled
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalLargeBodyOpening

/-! The exact angular frame on every high level of one selected opening. -/

noncomputable section
open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw QG.Canonical
open scoped Classical InnerProductSpace

namespace QG.Scalar.Microscopic.PhysicalInstalledStoredFrame

open PhysicalFillingOpening (HighLevel)
open StoredPartnerColumns (count)
open StoredAngularEnvelopeJets (envelope)
open StoredAngularProfiles (profile wave)
open StoredAngularUniformCut (fixedWeights_smooth)
open QG.Scalar.Binding (vacancyScalarSector)
open PhysicalHighBodyFactorTails (stored_single_sector)

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F} {s : IdleLaw.Setting}
  (P : QG.Canonical.BH.IdleLaw.Opening B s)

/-- No lower floor on the index is introduced beyond the original high-level test. -/
theorem mass_pos (i : HighLevel s) : 0 < mass s i.1 :=
  (show 0 < threshold s by unfold threshold r; positivity).trans i.2

/-- The literal six- or seven-leg Fock columns of the actual selected Haar frame. -/
structure Family (τ C : ℝ) where
  port_margin : 7*P.ports.C < C
  mesh_margin : P.d.C < C
  column : HighLevel s → P.partnerFrame.Index → x.H.E
  carries : ∀ i, PartnerFrame.Carries P.partnerFrame x (column i)
  stored : ∀ i a, BodyPlacement.Partner x s P.d.partner (mass s i.1) τ C (column i a)
  wave : ∀ i a, x.F.wave (count a.2.2) (column i a) =ᵐ[volume]
    vacancyScalarSector (StoredAngularProfiles.wave P.partnerFrame
      (envelope (τ := τ) P port_margin mesh_margin (mass_pos i) a.2.2).envelope (a.1,a.2.1))

variable {P} {τ C : ℝ}

/-- One family serves all requested graph orders and decay powers. -/
theorem exists_family (hp : 7*P.ports.C < C) (hd : P.d.C < C) : Nonempty (Family P τ C) := by
  have h (i : HighLevel s) := StoredAngularFock.install x P.partnerFrame
    (fun odd => (envelope (τ := τ) P hp hd (mass_pos i) odd).envelope)
    fixedWeights_smooth P.frame.uniform
  choose v hCarry hV using h
  exact ⟨⟨hp, hd, v, hCarry, fun i a => (hV i a).1, fun i a => (hV i a).2⟩⟩

@[simp] theorem scalarCount_eq (a : P.partnerFrame.Index) : PartnerBody.scalarCount a = count a.2.2 := by
  rfl

theorem Family.sectors (T : Family P τ C) (i : HighLevel s) (a : P.partnerFrame.Index) :
    BodyPlacement.Supported x (T.column i a) (fun n _ _ => n = PartnerBody.scalarCount a) := by
  let G := profile P.partnerFrame (envelope (τ := τ) P T.port_margin T.mesh_margin
    (mass_pos i) a.2.2).envelope (fixedWeights_smooth a.2.2) P.frame.uniform (a.1,a.2.1)
  have hOff := stored_single_sector x G (T.stored i a).1 (T.wave i a)
  intro n
  by_cases hn : n = count a.2.2
  · exact Eventually.of_forall fun _ _ _ => by rwa [scalarCount_eq]
  · filter_upwards [hOff n hn] with k hk σ hne
    exact (hne (congrFun hk σ)).elim

/-- Fix one original character index when assembling the base opening axes. -/
def Family.baseStored {b : Radius} (p : Body.Calibration b) (T : Family P τ C)
    (a : P.partnerFrame.Index) : PhysicalLargeBodyOpening.Stored P p τ C where
  column i _ := T.column i a
  physical i _ := T.stored i a

/-- The literal stored expansion for a full slice of the multiplicity axes. -/
def Family.withIndex {d : ℕ} (T : Family P τ C) (i : HighLevel s) (a : P.partnerFrame.Index) :
    PhysicalHighBodyInstalled.StoredInput P (mass s i.1) τ C (mass_pos i) (fun _ : Fin d => T.column i a) where
  port_margin := T.port_margin
  mesh_margin := T.mesh_margin
  column := T.column i
  carries := T.carries i
  placed := T.stored i
  read := T.wave i
  coordinates _ k := if k = a then 1 else 0
  expansion _ := by simp

end QG.Scalar.Microscopic.PhysicalInstalledStoredFrame
