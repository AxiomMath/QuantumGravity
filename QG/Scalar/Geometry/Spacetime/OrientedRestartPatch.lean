import QG.Scalar.Geometry.Spacetime.RestartCoordinateIsometry
import QG.Scalar.Geometry.Spacetime.RestartOrientation

/-! A restart isometry with its two closed-cone orientation laws. -/

noncomputable section

open Filter Matrix Set
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Geometry
open ScalarModel Canonical.CommonDevelopment

/-- A single positive vertical image gives an oriented open comparison
after shrinking a smooth local isometry. -/
theorem exists_oriented_restart_patch {A B : Wait}
    (E : OpenPartialHomeomorph Four Four)
    (hE : ∀ n : ℕ, ContDiffOn ℝ n E E.source ∧ ContDiffOn ℝ n E.symm E.target)
    (hScalar : ∀ p ∈ E.source, A.scalar p = B.scalar (E p))
    (hIso : ∀ p ∈ E.source, ∀ v w, metricPair (A.metric p) v w =
      metricPair (B.metric (E p)) (fderiv ℝ E p v) (fderiv ℝ E p w))
    (hAt : ∀ p ∈ E.source, p.1 ∈ A.times) (hBt : ∀ q ∈ E.target, q.1 ∈ B.times)
    (hADMa : ∀ p : Four, p.1 ∈ A.times → ∃ (h : Mat3) (N : ℝ) (V : Space3),
      h.PosDef ∧ 0 < N ∧ A.metric p = assemble h N (fun j => V j))
    (hADMb : ∀ q : Four, q.1 ∈ B.times → ∃ (h : Mat3) (N : ℝ) (V : Space3),
      h.PosDef ∧ 0 < N ∧ B.metric q = assemble h N (fun j => V j))
    (hVert : ∀ p : Four, p.1 ∈ A.times → metricPair (A.metric p) (1,0) (1,0) < 0)
    {z : Four} (hz : z ∈ E.source) (hImage : 0 < (fderiv ℝ E z (1,0)).1) :
    ∃ P : OpenComparison A B, z ∈ P.source ∧ P.source ⊆ E.source ∧ P.target ⊆ E.target ∧
      P.toFun = E ∧ P.invFun = E.symm ∧
      (∀ p ∈ P.source, ∀ w, 0 ≤ w.1 → metricPair (A.metric p) w w ≤ 0 →
        0 ≤ (fderiv ℝ P.toFun p w).1) ∧
      (∀ q ∈ P.target, ∀ w, 0 ≤ w.1 → metricPair (B.metric q) w w ≤ 0 →
        0 ≤ (fderiv ℝ P.invFun q w).1) := by
  have hEz := (hE 1).1.contDiffAt (E.open_source.mem_nhds hz)
  have hCont := (hEz.continuousAt_fderiv one_ne_zero).clm_apply
    (show ContinuousAt (fun _ : Four => ((1,0) : Four)) z from continuousAt_const)
  obtain ⟨N,hN,hNo,hzN⟩ := mem_nhds_iff.mp
    (hCont.fst.tendsto.eventually (isOpen_Ioi.mem_nhds hImage))
  let D := E.restrOpen N hNo
  let P : OpenComparison A B :=
    { source := D.source
      target := D.target
      source_open := D.open_source
      target_open := D.open_target
      toFun := E
      invFun := E.symm
      maps := D.mapsTo
      invMaps := D.mapsTo_symm
      leftInv := D.leftInvOn
      rightInv := D.rightInvOn
      smooth := fun n => ⟨(hE n).1.mono inter_subset_left,(hE n).2.mono inter_subset_left⟩
      carriesScalar := fun p hp => hScalar p hp.1
      isometry := fun p hp => hIso p hp.1
      future := fun p hp w hw => adm_isometry_preserves_orientation_of_timelike
        (hADMa p (hAt p hp.1)) (hADMb (E p) (hBt _ (E.map_source hp.1)))
        (fderiv ℝ E p) (hIso p hp.1) zero_lt_one (hVert p (hAt p hp.1)) (hN hp.2) hw }
  have hClosed (p : Four) (hp : p ∈ P.source) (w : Four) (hw : metricPair (A.metric p) w w ≤ 0) :
      0 ≤ w.1 ↔ 0 ≤ (fderiv ℝ P.toFun p w).1 :=
    adm_isometry_preserves_orientation_of_causal (hADMa p (hAt p hp.1))
      (hADMb _ (hBt _ (E.map_source hp.1))) (fderiv ℝ E p) (hIso p hp.1)
      zero_lt_one (hVert p (hAt p hp.1)) (hN hp.2) hw
  refine ⟨P,⟨hz,hzN⟩,inter_subset_left,inter_subset_left,rfl,rfl,
    fun p hp w hw hC => (hClosed p hp w hC).mp hw,?_⟩
  intro q hq w hw hW
  let p := P.invFun q
  let u := fderiv ℝ P.invFun q w
  have hp := P.invMaps hq
  have hpq := P.rightInv hq
  have hJ : fderiv ℝ P.toFun p u = w :=
    jacobian_inverse_apply E.symm (hE 1).2 (hE 1).1 hq.1 w
  have hu : metricPair (A.metric p) u u ≤ 0 := by
    rw [P.isometry p hp, hpq, hJ]
    exact hW
  apply (hClosed p hp u hu).mpr
  rwa [hJ]

end QG.Scalar.Geometry
