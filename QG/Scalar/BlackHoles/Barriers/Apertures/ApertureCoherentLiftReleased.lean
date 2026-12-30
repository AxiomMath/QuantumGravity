import QG.Scalar.BlackHoles.Barriers.Apertures.ApertureCoherentLiftFrozen

/-! The canonical released action on the whole spatial split before Fourier analysis. -/

noncomputable section

open Filter MeasureTheory Set
open QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.Recognition
open QG.Canonical.ReleasedColumn
open scoped Classical InnerProductSpace

namespace QG.Scalar.Barriers.ApertureCoherentLift

open private vacuum_pair_norm from QG.Scalar.BlackHoles.Barriers.Apertures.ApertureCoherentLiftHorizontal

variable {c : Constants} {x : Realized c} {e : ℝ} {input : ∀ X, FourCurrents x e X}
  (incident : QG.Canonical.SpatialInput.Incident input) (X : Space3)

/-- The raw incident identification is isometric precisely when the installed
four-current analysis covers the whole converted carrier. -/
theorem raw_isometry_iff : Isometry (incident.raw X) ↔ Function.Surjective (input X).analyse := by
  let A := (input X).analyse.toContinuousLinearMap
  let T := incident.toPorts X
  constructor
  · intro h
    have hnorm : ∀ w, ‖A.adjoint w‖ = ‖w‖ := by
      intro w
      have h' := (AddMonoidHomClass.isometry_iff_norm (incident.raw X)).mp h (T.symm w)
      change ‖A.adjoint (T (T.symm w))‖ = ‖T.symm w‖ at h'
      rw [T.apply_symm_apply, T.symm.norm_map] at h'
      exact h'
    have hA := A.adjoint.norm_map_iff_adjoint_comp_self.mp hnorm
    rw [ContinuousLinearMap.adjoint_adjoint] at hA
    exact fun w => ⟨A.adjoint w, DFunLike.congr_fun hA w⟩
  · intro h
    let U := LinearIsometryEquiv.ofSurjective (input X).analyse h
    have hA : A.adjoint = U.symm.toLinearIsometry.toContinuousLinearMap := U.adjoint_eq_symm
    have hraw : incident.raw X = A.adjoint.comp T.toLinearIsometry.toContinuousLinearMap := rfl
    rw [hraw, hA]
    exact U.symm.isometry.comp T.isometry

/-- The raw incident identification, now as an isometry. -/
def rawIso (h : Function.Surjective (input X).analyse) : Iso x.H x.H where
  toLinearMap := (incident.raw X).toLinearMap
  norm_map' := (AddMonoidHomClass.isometry_iff_norm (incident.raw X)).mp ((raw_isometry_iff incident X).mpr h)

variable {j : ℕ} {S : Split x.H x.H x.H} (T : TravelSplit x j S)

private theorem releaseFibreGram (Z : Iso x.H x.H) (h : Function.Surjective (input X).analyse) :
    Matrix.gram ℂ (fun p : x.H.E × x.H.E => S.pair p.1 p.2) =
      Matrix.gram ℂ (fun p : x.H.E × x.H.E => T.regroup
        (S.pair p.1 (Z (rawIso incident X h p.2)))) := by
  ext p q
  simp only [Matrix.gram_apply, T.regroup.inner_map_map, S.inner, Z.inner_map_map,
    (rawIso incident X h).inner_map_map]

/-- Act on the modulated incident column, keep the spatial spectator and
apply the native travel regrouping on the entire split carrier. -/
def releasedFibre (Z : Iso x.H x.H) (h : Function.Surjective (input X).analyse) : Iso x.H x.H :=
  (Finsupp.linearCombination ℂ fun p : x.H.E × x.H.E => T.regroup
      (S.pair p.1 (Z (rawIso incident X h p.2)))).extendOfIsometry (QG.Witness.pairTotal S)
    (fun f => (QG.Registration.combination_norm (releaseFibreGram incident X T Z h) f).symm)

theorem releasedFibre_onPair (Z : Iso x.H x.H) (h : Function.Surjective (input X).analyse)
    (a v : x.H.E) : releasedFibre incident X T Z h (S.pair a v) =
      T.regroup (S.pair a (Z (incident.raw X v))) := by
  let out (p : x.H.E × x.H.E) := T.regroup (S.pair p.1 (Z (rawIso incident X h p.2)))
  have h := LinearMap.extendOfIsometry_eq (Finsupp.linearCombination ℂ out) (QG.Witness.pairTotal S)
    (fun f => (QG.Registration.combination_norm (releaseFibreGram incident X T Z h) f).symm)
    (Finsupp.single (a,v) 1)
  change releasedFibre incident X T Z _ (S.pair a v) = out (a, v)
  simpa only [Finsupp.linearCombination_single, one_smul, out, releasedFibre] using h

/-- An isometric fibre with the exact canonical pair action forces the
same onto condition on the incoming analysis. -/
theorem analyse_surjective_of_fibre (Z A : Iso x.H x.H)
    (onPair : ∀ a v, A (S.pair a v) = T.regroup (S.pair a (Z (incident.raw X v)))) :
    Function.Surjective (input X).analyse := by
  apply (raw_isometry_iff incident X).mp
  apply (AddMonoidHomClass.isometry_iff_norm (incident.raw X)).mpr
  intro v
  have h := congrArg norm (onPair x.F.o v)
  rw [A.norm_map, T.regroup.norm_map, vacuum_pair_norm x.F S v,
    vacuum_pair_norm x.F S (Z (incident.raw X v)), Z.norm_map] at h
  exact h.symm

/-- On the actual `OnSystem` release field, surjectivity follows from
its declared pair action at each valid label. -/
theorem analyse_surjective_of_releasedOn {w : Field x} {f : Factors x} {J : ℝ}
    {F : Barrier} {B : QG.Canonical.BH.System w f J F} {vac : Op x.H}
    {promptShape : Tag → Front.Readout → Wave}
    {rows : ∀ R > 0, ∀ l, QG.Canonical.BH.valid B.clock.s l → Front.Readout → Recoil x R l}
    {sample : Bool → ℝ → Measure Front.Fine}
    (A : OnSystem B e input vac promptShape rows sample) (R : ℝ) (hR : 0 < R)
    (t : ℝ) (q : Front.Fine) (u : ℝ) (hl : QG.Canonical.BH.valid B.clock.s (atAge q t u X)) :
    Function.Surjective (input X).analyse :=
  analyse_surjective_of_fibre A.incident X ((A.placement R).travel (atAge q t u X).1)
    ((A.row R hR (atAge q t u X) hl q.2.2).modulated u)
    ((A.releasedField R hR t true).fibre (q,u,X)) (A.releasedOn R hR t q u X hl)

end QG.Scalar.Barriers.ApertureCoherentLift
