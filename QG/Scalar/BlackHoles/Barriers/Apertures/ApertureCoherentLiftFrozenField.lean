import QG.Scalar.BlackHoles.Barriers.Apertures.ApertureCoherentLiftReleaseFourier
import QG.Canonical.BlackHoles.FrozenField

/-! The old column on the original split, with the same full incident carrier. -/

noncomputable section

open QG.ScalarModel QG.ScalarModel.BH QG.Recognition
open QG.Canonical.ReleasedColumn
open scoped InnerProductSpace

namespace QG.Scalar.Barriers.ApertureCoherentLift

private theorem splitRight_isometry {H K L : Hilbert} (S : Split H K L) (V : Iso K K) :
    Isometry (S.right.pull V.toContinuousLinearMap) := by
  let A := S.right.pull V.toContinuousLinearMap
  apply (AddMonoidHomClass.isometry_iff_norm A).mpr
  apply A.norm_map_iff_adjoint_comp_self.mpr
  apply onTotal (QG.Witness.pairTotal S)
  rintro ⟨a,b⟩
  apply eqByTotal (QG.Witness.pairTotal S)
  rintro ⟨d,e⟩
  change ⟪S.pair d e, A.adjoint (A (S.pair a b))⟫_ℂ = ⟪S.pair d e, S.pair a b⟫_ℂ
  rw [ContinuousLinearMap.adjoint_inner_right]
  have hd : A (S.pair d e) = S.pair d (V e) := S.second _ _ _
  have ha : A (S.pair a b) = S.pair a (V b) := S.second _ _ _
  rw [hd, ha, S.inner, S.inner, V.inner_map_map]

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x} {J : ℝ}
  {F : Barrier} {B : QG.Canonical.BH.System w f J F}
  (a : QG.Canonical.BH.Inputs B) (j : ℕ) (q : Front.Fine)

/-- The literal optical operation of `FrozenField` is an isometry on the
whole carrier, including the full spectator of the original split. -/
def system_frozenOptical : Iso x.H x.H :=
  let P := a.released.placement (r j)
  let V := (a.released.frozen (QG.Canonical.SpatialInput.oldLabel q)).comp
    a.released.incident.field.symm.toLinearIsometry
  let A := P.residual.right.pull V.toContinuousLinearMap
  (P.travel j).regroup.comp
    { toLinearMap := A.toLinearMap
      norm_map' := (AddMonoidHomClass.isometry_iff_norm A).mp (splitRight_isometry P.residual V) }

theorem system_frozenOptical_apply (v : x.H.E) :
    system_frozenOptical a j q v = QG.Canonical.FrozenField.optical a j q v := rfl

theorem system_frozenOptical_onPair (d z : x.H.E) :
    let P := a.released.placement (r j)
    system_frozenOptical a j q (P.residual.pair d z) =
      (P.travel j).regroup (P.residual.pair d
        (a.released.frozen (QG.Canonical.SpatialInput.oldLabel q) (a.released.incident.field.symm z))) := by
  dsimp only
  rw [system_frozenOptical_apply]
  unfold QG.Canonical.FrozenField.optical
  dsimp only
  rw [(a.released.placement (r j)).residual.second]
  rfl

/-- Recover the opening action on every incident input, with the same
left spectator and the prescribed travel regrouping. -/
theorem system_frozenOptical_onOpening (hr : 0 < r j) (t u : ℝ) (X : Space3)
    (hl : QG.Canonical.BH.valid B.clock.s (atAge q t u X))
    (d : x.H.E) (v : (a.conversion X).ports.E) :
    let P := a.released.placement (r j)
    let l := atAge q t u X
    let row := a.released.row (r j) hr l hl q.2.2
    let age := IdleLaw.opens (IdleLaw.key l)
    system_frozenOptical a j q (P.residual.pair d (a.released.incident.field
      (a.released.incident.identify X v))) =
      (P.travel j).regroup (P.residual.pair d
        (row.phase age • row.flight.applyConverted (QG.Canonical.BH.Front.pulse a.profile l q.2.2) age v)) := by
  dsimp only
  rw [system_frozenOptical_onPair, LinearIsometryEquiv.symm_apply_apply]
  rw [a.released.frozenAt (r j) hr q t u X hl v]

/-- The original right vacuum is mapped to the same frozen column as in
`OldSource.actual`, without adjoining another vacuum factor. -/
theorem system_frozenOptical_onVacuum (d : x.H.E) :
    let P := a.released.placement (r j)
    system_frozenOptical a j q (P.residual.pair d x.o) =
      (P.travel j).regroup (P.residual.pair d
        (a.released.frozen (QG.Canonical.SpatialInput.oldLabel q) a.released.incident.vacuum)) := by
  dsimp only
  rw [system_frozenOptical_onPair, ← a.released.incident.fieldVacuum,
    LinearIsometryEquiv.symm_apply_apply]

end QG.Scalar.Barriers.ApertureCoherentLift
