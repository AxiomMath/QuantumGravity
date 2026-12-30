import QG.Scalar.Integration.Charts.End
import QG.Scalar.BlackHoles.Records.Histories.BareCarrier
import QG.Scalar.BlackHoles.Records.Outgoing.ClockWork
import QG.Recognition.JointDomains

/-! Field and stock prices of the actual relative entrance. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Records
open ScalarModel ScalarModel.BH ScalarModel.BH.Driven Recognition Witness

variable {c : Constants} {x : Realized c} {d : Mesh} {R : ℝ} {E : Base x d R}

private theorem poseOp_endMove (a : Pose) (g : Lorentz) (v : x.H.E) :
    Canonical.AppliedControls.poseOp x a g v = Transport.endMove x (0, c.length • a.1) g v := by
  unfold Canonical.AppliedControls.poseOp
  rw [mul_apply_eq_comp, ← x.C.translates]
  rfl

/-- Physical rotations and spatial translations preserve the maximal field graph
on the actual pose unitary. -/
theorem pose_energy_graph (a : Pose) (g : Lorentz) (hg : isRotation g a.2) (v w : x.H.E) :
    Graph x.D.energy.operator v w ↔
      Graph x.D.energy.operator
        (Canonical.AppliedControls.poseOp x a g v)
        (Canonical.AppliedControls.poseOp x a g w) := by
  have he : (fun p : Four => ((g.L p).1 : ℂ)) = fun p => (p.1 : ℂ) := by
    funext p
    rw [(hg p).1]
  rw [poseOp_endMove, poseOp_endMove, jointEnergy x.C]
  simpa only [he] using
    (QG.Scalar.Integration.endChargeGraph x (0, c.length • a.1) g
      (f := fun p => (p.1 : ℂ)) (by fun_prop) v w)

/-- Every spatial momentum of the posed field is controlled by the original
true energy graph norm, uniformly in the physical pose. -/
theorem pose_momentum_graph (a : Pose) (g : Lorentz) (hg : isRotation g a.2)
    {v w : x.H.E} (h : Graph x.D.energy.operator v w) (i : Axis) :
    ∃ z, Graph (x.C.momentum i) (Canonical.AppliedControls.poseOp x a g v) z ∧ ‖z‖ ≤ ‖w‖ := by
  obtain ⟨z, hz, hn⟩ := momentumControl x.C i ((pose_energy_graph a g hg v w).mp h)
  rw [poseOp_endMove, LinearIsometryEquiv.norm_map] at hn
  exact ⟨z, hz, hn⟩

/-- The true forward energy resolution is the time marginal of the joint
charge resolution, also at bounded spectral tests. -/
private theorem field_energy_bounded (t : ℝ) (v : x.H.E) :
    x.D.energy.bounded (forward c.hbar t) v =
      x.C.charge.bounded (fun p => forward c.hbar t p.1) v := by
  let B := (marginal x.C.charge measurable_fst).spectral
  have h (w : x.H.E) : B.law w = x.D.energy.law w := by
    let := B.finite w
    let := x.D.energy.finite w
    apply finiteMeasureExt
    intro s hs
    rw [B.mass _ _ hs, x.D.energy.mass _ _ hs, x.C.energy s hs]
    rfl
  have he : x.D.energy.bounded (forward c.hbar t) = B.bounded (forward c.hbar t) := by
    apply operatorDiag
    intro w
    rw [boundedDiag _ (forwardBB _ _), boundedDiag _ (forwardBB _ _), h]
  rw [he]
  exact DFunLike.congr_fun (marginalBounded x.C.charge measurable_fst (forwardBB _ _)) v

/-- The actual pose unitary commutes with physical wait through the joint
spectrum on the time coordinate. -/
theorem pose_wait_commutes (a : Pose) (g : Lorentz) (hg : isRotation g a.2)
    (t : ℝ) (v : x.H.E) :
    Canonical.AppliedControls.poseOp x a g (x.wait t v) =
      x.wait t (Canonical.AppliedControls.poseOp x a g v) := by
  have he : (fun p : Four => forward c.hbar t (g.L p).1) =
      fun p => forward c.hbar t p.1 := by
    funext p
    rw [(hg p).1]
  have hb : IsBoundedBorel (fun p : Four => forward c.hbar t p.1) :=
    ⟨(forwardBB _ _).1.comp measurable_fst, 1, fun p => (forwardNorm _ _ _).le⟩
  simp only [poseOp_endMove, Realized.wait, x.D.wait, field_energy_bounded]
  simpa only [he] using QG.Scalar.Integration.endChargeBounded x (0, c.length • a.1) g hb v

/-- A field operator commuting with the actual pose and any internal stock
operator pass through the installed placement on a product input.
The rotor wave and Haar measure are those of the physical frame. -/
theorem placed_fieldStock_pair (P : Canonical.AppliedControls.Frame E)
    (A : Op x.H) (B : Op E.internal)
    (hA : ∀ᵐ a ∂(volume.prod E.frame.μ), ∀ v,
      Canonical.AppliedControls.poseOp x a (P.rotation a.2) (A v) =
        A (Canonical.AppliedControls.poseOp x a (P.rotation a.2) v))
    (v : x.H.E) (u : E.internal.E) (y : E.frame.body.E) :
    E.kit.split.left.pull A
      (E.kit.split.right.pull (E.extras.left.pull B)
        (E.placed (E.kit.split.pair v (E.extras.pair u y)))) =
    E.placed (E.kit.split.pair (A v) (E.extras.pair (B u) y)) := by
  let col (v : x.H.E) (u : E.internal.E) (y : E.frame.body.E) :=
    P.tensor.pair (E.localFrame.pair v u) y
  let L := E.kit.split.left.pull A
  let M := E.kit.split.right.pull (E.extras.left.pull B)
  have hc (v : x.H.E) (u : E.internal.E) (y : E.frame.body.E) :
      col v u y = E.kit.split.pair v (E.extras.pair u y) := P.simple v u y
  have hp (v : x.H.E) (u : E.internal.E) (y : E.frame.body.E) :
      E.positions (col v u y) =ᵐ[volume.prod E.frame.μ] fun a =>
        P.rotorWave y a • E.localFrame.pair v u :=
    (P.chart (col v u y)).symm.trans (P.relative (E.localFrame.pair v u) y)
  have hplaced (v : x.H.E) (u : E.internal.E) (y : E.frame.body.E) :
      E.positions (E.placed (col v u y)) =ᵐ[volume.prod E.frame.μ] fun a =>
        P.rotorWave y a • E.localFrame.pair
          (Canonical.AppliedControls.poseOp x a (P.rotation a.2) v) u := by
    refine ((P.chart (E.placed (col v u y))).symm.trans
      (P.placed (E.localFrame.pair v u) y)).mono ?_
    intro a ha
    simpa only [E.localFrame.first] using ha
  have h_adj (v : x.H.E) (u : E.internal.E) (y : E.frame.body.E) :
      M.adjoint (L.adjoint (col v u y)) = col (A.adjoint v) (B.adjoint u) y := by
    simp only [L, M, ← pullAdjoint, hc, E.kit.split.first, E.kit.split.second, E.extras.first]
  rw [← hc, ← hc]
  change L (M (E.placed (col v u y))) = E.placed (col (A v) (B u) y)
  apply eqByTotal (splitTriple_total E.localFrame P.tensor)
  rintro ⟨⟨v', u'⟩, y'⟩
  change ⟪col v' u' y', L (M (E.placed (col v u y)))⟫_ℂ =
    ⟪col v' u' y', E.placed (col (A v) (B u) y)⟫_ℂ
  rw [← ContinuousLinearMap.adjoint_inner_left L, ← ContinuousLinearMap.adjoint_inner_left M,
    h_adj, (E.positionRep _ _).2, (E.positionRep _ _).2]
  apply integral_congr_ae
  filter_upwards [hp (A.adjoint v') (B.adjoint u') y', hplaced v u y, hp v' u' y',
    hplaced (A v) (B u) y, hA] with a h₁ h₂ h₃ h₄ ha
  rw [h₁, h₂, h₃, h₄, ha v]
  simp only [inner_smul_left, inner_smul_right, E.localFrame.inner,
    ContinuousLinearMap.adjoint_inner_left]

end QG.Scalar.Records
