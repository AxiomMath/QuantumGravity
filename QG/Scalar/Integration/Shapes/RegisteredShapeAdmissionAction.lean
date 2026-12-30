import QG.Scalar.Integration.Shapes.RegisteredShapeOriginalWalk
import QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalMountedPlacedActions
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalOpeningContinuation

/-! The installed admission changes coordinates under scalar sign and rest
rotation, using the full physical actions on the old and new legs. -/

noncomputable section

open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw QG.Canonical
open QG.Scalar.Binding QG.Scalar.Microscopic QG.Boson QG.Recognition

namespace QG.Scalar.Integration.RegisteredEmission.ShapeGrid

open QG.Canonical.BH.IdleLaw (Feed Opening)
open QG.Canonical.PolygonView (rotate)
open private rotMatrix inverseRotation rotMatrix_proper rotMatrix_inverse
  inverseRotation_inverse rotate_rotMatrix rotate_mul from QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalAdmittedRotation
open private lorentz_ext from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingNeutralSpectral
open private boost_eq from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalOpeningContinuation
open private partnerParityAmp_valid from QG.Scalar.BlackHoles.Microscopic.Partners.PartnerPhysicalRotation
open private screenMap_rest from QG.Scalar.BlackHoles.Binding.Vacancies.BindingSourceRotation

set_option autoImplicit false

namespace OriginalWalk

private theorem physical_rest_apply {g : Mat3} {L : Lorentz} (hL : L.L (1, 0) = (1, 0))
    (hSpatial : ∀ v : Space3, ∀ i, (L.L (0, v)).2 i = g.mulVec v i) (q : Four) :
    L.L q = (q.1, rotate g q.2) := by
  rw [vacancyLorentzRotation_apply L hL]
  congr 1
  ext i
  change (vacancyLorentzRotation L hL).val q.2 i = g.mulVec q.2 i
  rw [← hSpatial]
  exact (congrArg (fun r : Four => r.2 i) (vacancyLorentzRotation_apply L hL (0, q.2))).symm

private theorem parity_transform_rest (L : Lorentz) (hL : L.L (1, 0) = (1, 0)) (a : Amp) :
    transformAmp L (partnerParityAmp a) = partnerParityAmp (transformAmp L a) := by
  let R := (vacancyLorentzRotation L hL).val
  have hinv (k : Space3) : (L.L.symm (nullVec k)).2 = R.symm k := by
    have he := congrArg (fun q : Four => q.2) (vacancyLorentzRotation_inverse_apply L hL (nullVec k))
    exact he
  have hscreen (k : Space3) (i : Axis) : screenMap L (-k) i = screenMap L k i := by
    rw [screenMap_rest L hL, screenMap_rest L hL, norm_neg, PiLp.neg_apply, neg_div,
      neg_smul, map_neg, smul_neg, neg_neg]
  funext k i
  rcases i with ⟨i,j⟩ | ⟨⟩ <;>
    simp only [partnerParityAmp, transformAmp, hinv, map_neg, norm_neg, hscreen]

variable {c : Constants} {x : Realized c} {H : QG.ScalarModel.Null.Harmonics} {F : Barrier}
  {s : IdleLaw.Setting} {P : OriginalWalk x H F s}

private theorem spinFrame_identity : spinFrame (1 : Mat3) := by
  simp [spinFrame]

private theorem axes_rotation_one (v : x.H.E) : P.axes.rotation 1 v = v := by
  obtain ⟨L, hL, hSpatial, hAxes⟩ := P.axes.physical 1 spinFrame_identity
  have he : L = identityBoost := by
    apply lorentz_ext
    apply LinearEquiv.ext
    intro q
    rw [physical_rest_apply hL hSpatial]
    change (q.1, rotate 1 q.2) = q
    rw [show rotate 1 q.2 = q.2 by
      change WithLp.toLp 2 ((1 : Mat3).mulVec q.2.ofLp) = q.2
      rw [Matrix.one_mulVec]]
  rw [hAxes, he, boost_eq]
  exact (visitSectors x).boost_identity v

private theorem axes_rotation_rest (L : Lorentz) (hL : L.L (1, 0) = (1, 0)) :
    P.axes.rotation (rotMatrix (vacancyLorentzRotation L hL)) = x.F.boost L := by
  let R := vacancyLorentzRotation L hL
  obtain ⟨L', hL', hSpatial, hAxes⟩ := P.axes.physical (rotMatrix R) (rotMatrix_proper R)
  have he : L' = L := by
    apply lorentz_ext
    apply LinearEquiv.ext
    intro q
    rw [physical_rest_apply hL' hSpatial, vacancyLorentzRotation_apply L hL, rotate_rotMatrix]
  rw [hAxes, he]

private theorem axes_rotation_mul {g h : Mat3} (hg : spinFrame g) (hh : spinFrame h)
    (v : x.H.E) :
    P.axes.rotation (g * h) v = P.axes.rotation g (P.axes.rotation h v) := by
  obtain ⟨Lg, hLg, hsG, hG⟩ := P.axes.physical g hg
  obtain ⟨Lh, hLh, hsH, hH⟩ := P.axes.physical h hh
  obtain ⟨Lm, hLm, hsM, hM⟩ := P.axes.physical (g * h) (StoredAngularAction.spinFrame_mul hg hh)
  have he : Lm = composeBoost Lg Lh := by
    apply lorentz_ext
    apply LinearEquiv.ext
    intro q
    change Lm.L q = Lg.L (Lh.L q)
    rw [physical_rest_apply hLm hsM, physical_rest_apply hLh hsH, physical_rest_apply hLg hsG,
      rotate_mul]
  rw [hM, hG, hH, he, boost_eq, boost_eq, boost_eq]
  exact ((visitSectors x).boost_compose Lg Lh v).symm

private theorem axes_parity_rest (L : Lorentz) (hL : L.L (1, 0) = (1, 0)) (v : x.H.E) :
    x.F.boost L (P.axes.parity v) = P.axes.parity (x.F.boost L v) := by
  let T := visitSectors x
  have he : P.axes.parity.trans (x.F.boost L) = (x.F.boost L).trans P.axes.parity := by
    apply unitaryOnTotal T.total
    rintro ⟨a, ha⟩
    rw [show T.expVec a = x.F.expVec a from visitSectors_expVec x a ha]
    change x.F.boost L (P.axes.parity (x.F.expVec a)) = P.axes.parity (x.F.boost L (x.F.expVec a))
    have hParity (f : Amp) (hf : Amplitude f) :
        P.axes.parity (x.F.expVec f) = x.F.expVec (partnerParityAmp f) :=
      P.axes.parityAction f hf
    rw [hParity a ha, x.F.helicity L _ (partnerParityAmp_valid ha), x.F.helicity L a ha,
      hParity _ (transform_valid L ha), parity_transform_rest L hL]
  exact DFunLike.congr_fun he v

private theorem full_sign (g : Mat3) (e : PartnerFrame.Signs) (v : x.H.E) :
    P.axes.full g e v =
      x.θ.boundary.symmetry.sign (P.axes.full g (e.1, !e.2) v) := by
  have hs (y : x.H.E) := RowSign.involutive x.θ.boundary.symmetry y
  obtain ⟨a,b⟩ := e
  cases a <;> cases b <;> simp [PartnerSplit.Data.full, PartnerSplit.signedAction, hs]

private theorem full_rotation {g : Mat3} (hg : spinFrame g) (e : PartnerFrame.Signs)
    (L : Lorentz) (hL : L.L (1, 0) = (1, 0)) (v : x.H.E) :
    let R := vacancyLorentzRotation L hL
    P.axes.full g e v = x.F.boost L (P.axes.full (rotMatrix (inverseRotation R) * g) e v) := by
  let R := vacancyLorentzRotation L hL
  let I := inverseRotation R
  let g' := rotMatrix I * g
  have hg' : spinFrame g' := StoredAngularAction.spinFrame_mul (rotMatrix_proper I) hg
  have hFrame : rotMatrix R * g' = g := by
    have h := rotMatrix_inverse I
    rw [show inverseRotation I = R from inverseRotation_inverse R] at h
    change rotMatrix R * (rotMatrix I * g) = g
    rw [← Matrix.mul_assoc, h, one_mul]
  have hRot (y : x.H.E) : P.axes.rotation g y = x.F.boost L (P.axes.rotation g' y) := by
    rw [← hFrame, axes_rotation_mul (rotMatrix_proper R) hg', axes_rotation_rest L hL]
  have hSign (y : x.H.E) : x.F.boost L (x.θ.boundary.symmetry.sign y) =
      x.θ.boundary.symmetry.sign (x.F.boost L y) :=
    DFunLike.congr_fun (RowSign.rotation_sign x L hL).eq y
  change P.axes.full g e v = x.F.boost L (P.axes.full g' e v)
  obtain ⟨a,b⟩ := e
  cases a <;> cases b <;>
    simp only [PartnerSplit.Data.full, PartnerSplit.signedAction,
      LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.coe_refl, id_eq,
      Bool.false_eq_true, ite_false, ite_true]
  · exact hRot v
  · rw [hRot, hSign]
  · rw [hRot, axes_parity_rest L hL]
  · rw [hRot, hSign, axes_parity_rest L hL]

private theorem admission_action_of_full (G : Entry P) (U : Unitary x.H x.H)
    {g g' d : Mat3} {e e' a : PartnerFrame.Signs}
    (hg : spinFrame g) (hg' : spinFrame g') (hd : spinFrame d)
    (hD : ∀ w, P.axes.full d a w = U w)
    (hFull : ∀ w, P.axes.full g e w = U (P.axes.full g' e' w)) :
    let A := G.admission
    let S := G.sections.pre
    let D := A.rotate d a
    (∀ v, U (S v) = S (D v)) ∧
      (∀ v, (A.rotate g e).symm v = (A.rotate g' e').symm (D.symm v)) ∧
      (∀ w, P.axes.full g e w = U (P.axes.full g' e' w)) := by
  let A := G.admission
  let S := G.sections.pre
  let D := A.rotate d a
  have hOld (v : (Dits P.orient).E) : U (S v) = S (D v) :=
    (hD (S v)).symm.trans (A.action d hd a v)
  have hForward (v : (Dits P.orient).E) : A.rotate g e v = D (A.rotate g' e' v) := by
    apply S.injective
    rw [← A.action g hg e, ← hOld, ← A.action g' hg' e', hFull]
  refine ⟨hOld, ?_, hFull⟩
  intro v
  apply (A.rotate g e).injective
  rw [(A.rotate g e).apply_symm_apply, hForward, (A.rotate g' e').apply_symm_apply,
    D.apply_symm_apply]

/-- Scalar sign acts on the original old section, the inverse entrance
coordinates, and the entire full field at the flipped second sign. -/
theorem admission_sign (G : Entry P) {g : Mat3} (hg : spinFrame g) (e : PartnerFrame.Signs) :
    let A := G.admission
    let S := G.sections.pre
    let U := x.θ.boundary.symmetry.sign
    let D := A.rotate 1 (false, true)
    let e' := (e.1, !e.2)
    (∀ v, U (S v) = S (D v)) ∧
      (∀ v, (A.rotate g e).symm v = (A.rotate g e').symm (D.symm v)) ∧
      (∀ w, P.axes.full g e w = U (P.axes.full g e' w)) := by
  apply admission_action_of_full G x.θ.boundary.symmetry.sign hg hg spinFrame_identity
  · intro v
    change x.θ.boundary.symmetry.sign (P.axes.rotation 1 v) =
      x.θ.boundary.symmetry.sign v
    rw [axes_rotation_one]
  · exact full_sign g e

/-- A rest rotation acts on the original old section, the inverse
entrance coordinates, and the entire full field at the pulled-back frame. -/
theorem admission_rotation (G : Entry P) {g : Mat3} (hg : spinFrame g) (e : PartnerFrame.Signs)
    (L : Lorentz) (hL : L.L (1, 0) = (1, 0)) :
    let A := G.admission
    let S := G.sections.pre
    let R := vacancyLorentzRotation L hL
    let U := x.F.boost L
    let D := A.rotate (rotMatrix R) (false, false)
    let g' := rotMatrix (inverseRotation R) * g
    (∀ v, U (S v) = S (D v)) ∧
      (∀ v, (A.rotate g e).symm v = (A.rotate g' e).symm (D.symm v)) ∧
      (∀ w, P.axes.full g e w = U (P.axes.full g' e w)) := by
  let R := vacancyLorentzRotation L hL
  have hg' : spinFrame (rotMatrix (inverseRotation R) * g) :=
    StoredAngularAction.spinFrame_mul (rotMatrix_proper (inverseRotation R)) hg
  apply admission_action_of_full G (x.F.boost L) hg hg' (rotMatrix_proper R)
  · intro v
    change P.axes.rotation (rotMatrix R) v = x.F.boost L v
    rw [axes_rotation_rest L hL]
  · exact full_rotation hg e L hL

end OriginalWalk

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x} {J : ℝ}
  {F : Barrier} {B : QG.Canonical.BH.System w f J F} {s : IdleLaw.Setting}
  {P : Opening B s} {b : Radius} {p : Body.Calibration b}

/-- Scalar sign acts on the original old section, the inverse entrance
coordinates, and the entire full field at the flipped second sign. -/
theorem admission_sign (G : Feed p P) {g : Mat3} (hg : spinFrame g) (e : PartnerFrame.Signs) :
    let A := G.admission
    let S := G.sections.pre
    let U := x.θ.boundary.symmetry.sign
    let D := A.rotate 1 (false, true)
    let e' := (e.1, !e.2)
    (∀ v, U (S v) = S (D v)) ∧
      (∀ v, (A.rotate g e).symm v = (A.rotate g e').symm (D.symm v)) ∧
      (∀ w, P.axes.full g e w = U (P.axes.full g e' w)) :=
  OriginalWalk.admission_sign (OriginalWalk.ofFeed G) hg e

/-- A rest rotation acts on the original old section, the inverse
entrance coordinates, and the entire full field at the pulled-back frame. -/
theorem admission_rotation (G : Feed p P) {g : Mat3} (hg : spinFrame g) (e : PartnerFrame.Signs)
    (L : Lorentz) (hL : L.L (1, 0) = (1, 0)) :
    let A := G.admission
    let S := G.sections.pre
    let R := vacancyLorentzRotation L hL
    let U := x.F.boost L
    let D := A.rotate (rotMatrix R) (false, false)
    let g' := rotMatrix (inverseRotation R) * g
    (∀ v, U (S v) = S (D v)) ∧
      (∀ v, (A.rotate g e).symm v = (A.rotate g' e).symm (D.symm v)) ∧
      (∀ w, P.axes.full g e w = U (P.axes.full g' e w)) :=
  OriginalWalk.admission_rotation (OriginalWalk.ofFeed G) hg e L hL

end QG.Scalar.Integration.RegisteredEmission.ShapeGrid
