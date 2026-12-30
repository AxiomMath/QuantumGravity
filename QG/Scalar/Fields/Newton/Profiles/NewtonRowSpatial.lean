import QG.Scalar.Integration.SlowRows.RegisteredShellFineTrial
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialActiveCountCommutation

/-! Ambient spatial support of a joint event on the active trial row. -/

noncomputable section

open Set MeasureTheory
open scoped Classical

namespace QG.Scalar.Fields

open ScalarModel Recognition Scattering Canonical Canonical.RadialDelay
open QG.Scalar.Binding
open FixedSpectrumAssembly (restrictOp restrictOp_projection coordinates_restrictOp)
open BoundedBlockSpectrum (boundedSpectrum_commutes)
open private registeredShellCoarseEdge_pos from QG.Scalar.Integration.SlowRows.RegisteredShellFineTrial
open private activeRow_spatialClass_commutes
  from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialActiveCountCommutation
open private productEvent_commutes_of_marginals
  from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialLocalCountReduction
open private active_commutes_charge from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialReserveDecision
open private coarseRowTrialCharge_snd from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialRoundedSpectrum
open private coarseSpatialCut_projection from QG.Scalar.Scattering.UpperClock.Operators.UpperCoarseTrial

set_option autoImplicit false

/-- A raw joint event inside the spatial ball gives a vector in the
ambient physical spatial cutoff when applied to the active row input. -/
theorem newton_row_spatial {c : Constants} {x : Realized c} {M : UpperMesh} {ϑ : LogMass.Cutoff}
    {d : Design c M} {V : CellReserve.Data x M ϑ}
    {r ζ : ℝ} {C : ℕ → Op x.H}
    {A : CellRegion.Data x d.windows V.blocks.a V.blocks.trialPower}
    {S : TrialShellBounds x.F.energy C r ζ}
    (T : QG.Scalar.Integration.RegisteredShellFineTrial (d := d) (V := V) A S)
    (hA : ∀ k, Commute (C k) A.active)
    (hSpatial : ∀ k B, MeasurableSet B → Commute (C k) (x.F.charge.P (Prod.snd ⁻¹' B)))
    (i : ℕ) (b : ℝ) (v : x.H.E) {U : Set Four} (hU : MeasurableSet U)
    (hSub : U ⊆ {p | ‖p.2‖ < b}) :
    let u := (T.rowJoint (some i)).P U (T.rows.coordinates (A.active v) (some i))
    coarseSpatialCut x b u.val = u.val := by
  intro u
  let F := T.rows
  let q := QG.Scalar.Integration.registeredShellCoarseEdge c V.blocks
  let hq := registeredShellCoarseEdge_pos c V.blocks
  let K := fun k => coarseRoundedTrialCut x (hq k)
    (S.compression_selfAdjoint (32 * q k)) (T.firstCoefficient k)
  let Z := shellSecondTrialRow x S F q hq T.secondCoefficient (some i)
  let Ball : Set Space3 := {p | ‖p‖ < b}
  let D : Set Four := Prod.snd ⁻¹' Ball
  let Q := coarseSpatialCut x b
  have hBall : MeasurableSet Ball := measurableSet_lt continuous_norm.measurable measurable_const
  have hD : MeasurableSet D := measurable_snd hBall
  have hQ : IsStarProjection Q :=
    ⟨(coarseSpatialCut_projection x b).2, (coarseSpatialCut_projection x b).1⟩
  have hQCharge (W : Set Four) (hW : MeasurableSet W) : Commute Q (x.F.charge.P W) :=
    projectionsCommute x.F.charge hD hW
  have hQA : Commute Q A.active := (active_commutes_charge x A hD).symm
  have hAProj : IsStarProjection A.active := ⟨A.projection.2, A.projection.1⟩
  have hSecond (Y : Op x.H) (hY : IsStarProjection Y)
      (hCharge : ∀ W : Set Four, MeasurableSet W → Commute Y (x.F.charge.P W))
      (hShell : ∀ k, Commute (C k) Y) :
      ∃ hRowY : Commute (F.projection (some i)) Y,
        Commute Z (restrictOp F Y (some i) hRowY) := by
    have hEnergy (W : Set ℝ) (hW : MeasurableSet W) : Commute Y (x.F.energy.P W) := by
      rw [x.F.totalEnergy W hW]
      exact hCharge _ (measurable_fst hW)
    have hBoundary (k : ℕ) : Commute (K k) Y :=
      coarseRoundedShellTrialCut_commutes_local x S (hq k) (T.firstCoefficient k) Y hY
        hEnergy (hCharge _ (measurableSet_lt measurable_snd.norm measurable_const))
        (fun j _ => hShell j)
    have hRowY : Commute (F.projection (some i)) Y := by
      change Commute (T.rows.row i) Y
      rw [T.decisions]
      exact coarseTrialRow_commutes_incident K Y i (hBoundary i) (fun k _ => hBoundary k)
    exact ⟨hRowY, shellSecondTrialRow_commutes_local x S F q hq T.secondCoefficient i Y hY
      hRowY hEnergy (fun k _ => hShell k)⟩
  obtain ⟨hRowQ, hZQ⟩ := hSecond Q hQ hQCharge (fun k => hSpatial k Ball hBall)
  obtain ⟨hRowA, hZA⟩ := hSecond A.active hAProj (fun _ hW => active_commutes_charge x A hW) hA
  let Y := Q * A.active
  have hRowY : Commute (F.projection (some i)) Y := hRowQ.mul_right hRowA
  let Yrow := restrictOp F Y (some i) hRowY
  have hRestrict : Yrow =
      restrictOp F Q (some i) hRowQ * restrictOp F A.active (some i) hRowA := rfl
  have hReduce : Commute Yrow ((T.rowJoint (some i)).P U) := by
    rw [hRestrict]
    apply productEvent_commutes_of_marginals (T.rowJoint (some i)) _ _ _ hU
    · intro W hW
      rw [T.secondEnergy (some i) W hW]
      exact ((boundedSpectrum_commutes _ _ _ (restrictOp_projection F Q hQ (some i) hRowQ)
        hZQ hW).symm).mul_left
        ((boundedSpectrum_commutes _ _ _ (restrictOp_projection F A.active hAProj (some i) hRowA)
          hZA hW).symm)
    · intro W hW
      exact activeRow_spatialClass_commutes x A F T.joint T.rowJoint q i T.spatial
        (T.activeEvent i) hRowA Q hRowQ hQA hQCharge hW
  let E := T.rowJoint (some i)
  let f := F.coordinates (A.active v) (some i)
  let g := E.P D f
  have hPre : coarseRowTrialCharge q i ⁻¹' D = D := by
    ext p
    simp only [D, mem_preimage, coarseRowTrialCharge_snd]
  have hBig : g = F.coordinates (Q (A.active v)) (some i) := by
    have h := T.activeEvent i D hD v
    have hRead : T.joint.P D = Q := T.spatial Ball hBall
    rw [hRead, hPre] at h
    exact h.symm
  have hYFix : Y (Q (A.active v)) = Q (A.active v) := by
    have hAA : A.active (A.active v) = A.active v := DFunLike.congr_fun A.projection.2 v
    have hQQ : Q (Q (A.active v)) = Q (A.active v) :=
      DFunLike.congr_fun hQ.isIdempotentElem.eq (A.active v)
    have hAQ : A.active (Q (A.active v)) = Q (A.active (A.active v)) :=
      DFunLike.congr_fun hQA.symm.eq (A.active v)
    change Q (A.active (Q (A.active v))) = _
    rw [hAQ, hAA, hQQ]
  have hgFix : Yrow g = g := by
    change restrictOp F Y (some i) hRowY g = g
    rw [hBig, ← coordinates_restrictOp F Y (some i) hRowY, hYFix]
  have hIntersect : E.P U * E.P D = E.P U := by
    rw [← E.inter _ _ hU hD, inter_eq_left.mpr (show U ⊆ D from hSub)]
  have hNested : E.P U g = u := DFunLike.congr_fun hIntersect f
  have huFix : Yrow u = u := calc
    _ = Yrow (E.P U g) := by rw [hNested]
    _ = E.P U (Yrow g) := DFunLike.congr_fun hReduce.eq g
    _ = u := by rw [hgFix, hNested]
  have hYuv : Y u.val = u.val := congrArg (fun z : (F.block (some i)).E => z.val) huFix
  change Q u.val = u.val
  calc
    Q u.val = Q (Y u.val) := by rw [hYuv]
    _ = Y u.val := DFunLike.congr_fun hQ.isIdempotentElem.eq (A.active u.val)
    _ = u.val := hYuv

end QG.Scalar.Fields
