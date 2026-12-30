import QG.Canonical.BlackHoles.PartnerEntry

/-! Read the entrance representation through the actual labelled complementary sections of
the old field. -/

noncomputable section
open MeasureTheory
namespace QG.Canonical.EntryFrame
open ScalarModel ScalarModel.BH ScalarModel.Null ScalarModel.BH.IdleLaw BH.OldSource

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J R : ℝ} {F : Barrier} {B : BH.System w f J F}
  {s : ScalarModel.BH.IdleLaw.Setting} {d : Mesh s} {n m : ℕ}
  {L : BH.IdleLaw.Frames s n (dimension d m)} {D : PartnerFrame.Data s L.μ}
  {P : PartnerPorts.Data x B.H F d D} {W : PartnerSplit.Data P}
  {S : Sections x L} {I : BH.Inputs B} {hR : 0 < R}

def turn (g : Mat3) (a : PartnerFrame.Signs) (X : Space3) : Space3 :=
  let Y := WithLp.toLp 2 (g.mulVec X)
  if a.1 then -Y else Y

def label (a : PartnerFrame.Signs) (q : Front.Fine) : Front.Fine :=
  if a.2 then Front.reverse q else q

/-- The action on the residual multiplicity must realize the physical
action on the same released coordinates. In those coordinates the centre
(or its dual momentum) and the old travelling Fock space rotate separately.
The signed prompt stays attached to the complementary section. -/
structure Induced (A : PartnerEntry.Admission W S) (E : Labelled I R hR S) : Prop where
  invariant : MeasurePreserving Front.reverse (I.released.placement R).labelMeasure
    (I.released.placement R).labelMeasure
  coordinates : ∀ g, spinFrame g → ∀ a : PartnerFrame.Signs,
    let U := W.full g a
    let K := I.released.placement R
    ∃ M : Front.Fine → Unitary x.H x.H,
      let move := fun q => K.residual.left.pull (unitaryOp (M q)) *
        K.residual.right.pull (unitaryOp U)
      (∀ v, ∀ᵐ p : ReleasedColumn.JointIndex ∂K.labelMeasure.prod volume,
        p.1.1.1 = s.1 →
        K.output.read (K.working (U v))
          (label a p.1,p.2.1,p.2.2.1,turn g a p.2.2.2) =
          move p.1 (K.output.read (K.working v) p)) ∧
      (∀ t v, ∀ᵐ p ∂measure I R,
        actual I R hR s t (U v) (label a p.1,p.2.1,turn g a p.2.2) =
          move p.1 (actual I R hR s t v p)) ∧
      ∀ v u, ∀ᵐ q ∂K.labelMeasure,
        E.split.pair (E.labels (S.pre (A.rotate g a v)) (label a q)) (U u) =
          move q (E.split.pair (E.labels (S.pre v) q) u)

end QG.Canonical.EntryFrame
