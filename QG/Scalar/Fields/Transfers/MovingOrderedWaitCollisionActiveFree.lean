import QG.Scalar.Fields.Transfers.MovingOrderedWaitCollisionOrderedFree

/-! The measured compact row retains both free limits after compression
to the physical active soft and hard bands. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Removal Scattering Recognition Canonical.LogMass
open private collisionActiveRestriction from QG.Scalar.Fields.Transfers.MovingOrderedWaitCollisionActiveCompression
open private hardOriginalEnergy_measurable from QG.Scalar.Fields.Transfers.MovingHardSpectatorOrbit

variable {c : Constants} {V : Set Space3} (hV : MeasurableSet V) (h r : ℝ)

private def collisionActiveRestrictedFree (p b : ℕ) (t : ℝ) :
    Lp ℂ 2 ((dm (p+b)).restrict (movingOrderedWait_collisionActiveEvent V h r p b)) ≃ₗᵢ[ℂ]
      Lp ℂ 2 ((dm (p+b)).restrict (movingOrderedWait_collisionActiveEvent V h r p b)) :=
  trialPhaseIsometry _ (φ := fun z : Modes (p+b) => -(t * (freeTotal c.hbar z.1).1 / c.hbar))
    (Measurable.neg (Measurable.div ((hardOriginalEnergy_measurable c.hbar (p+b)).const_mul t) measurable_const))

/-- The free phase on the measured active soft and hard legs. -/
def movingOrderedWait_collisionActiveFree (p b : ℕ) (t : ℝ) :
    CollisionActiveL2 V h r p b ≃ₗᵢ[ℂ] CollisionActiveL2 V h r p b :=
  let J := movingOrderedWait_collisionActiveChart hV h r p b
  (J.trans (collisionActiveRestrictedFree (c := c) (V := V) h r p b t)).trans J.symm

private theorem collisionActiveRestriction_free (p b : ℕ) (t : ℝ) (v : Lp ℂ 2 (dm (p+b))) :
    collisionActiveRestriction hV h r p b (hardSpectatorOriginalFree c (p+b) t v) =
      movingOrderedWait_collisionActiveFree (c := c) hV h r p b t
        (collisionActiveRestriction hV h r p b v) := by
  let J := movingOrderedWait_collisionActiveChart hV h r p b
  let S := movingOrderedWait_collisionActiveEvent V h r p b
  let R := LpToLpRestrictCLM _ ℂ ℂ (dm (p+b)) 2 S
  let U := hardSpectatorOriginalFree c (p+b) t
  let W := collisionActiveRestrictedFree (c := c) (V := V) h r p b t
  have ht : R (U v) = W (R v) := by
    apply Lp.ext
    have hu := (hardSpectatorOriginalFree_ae c (p+b) t v).filter_mono
      (ae_mono (Measure.restrict_le_self (s := S)))
    have hw : ⇑(W (R v)) =ᵐ[(dm (p+b)).restrict S] fun z =>
        cis (-(t * (freeTotal c.hbar z.1).1 / c.hbar)) * R v z :=
      trialPhaseIsometry_ae _ _ (R v)
    filter_upwards [LpToLpRestrictCLM_coeFn ℂ S (U v), LpToLpRestrictCLM_coeFn ℂ S v, hu, hw]
      with z h₁ h₂ h₃ h₄
    exact h₁.trans (h₃.trans ((congrArg
      (fun a : ℂ => cis (-(t * (freeTotal c.hbar z.1).1 / c.hbar)) * a) h₂).symm.trans h₄.symm))
  change J.symm (R (U v)) = J.symm (W (J (J.symm (R v))))
  rw [J.apply_symm_apply, ht]

private theorem collisionCis_inverse (h t E : ℝ) :
    cis (-(t*E/h)) * cis (-(-t*E/h)) = 1 := by
  have he : -(-t*E/h) = t*E/h := by ring
  rw [he]
  simp [cis, ← Complex.exp_add]

private theorem collisionActiveFree_symm (p b : ℕ) (t : ℝ) :
    (movingOrderedWait_collisionActiveFree (c := c) hV h r p b t).symm =
      movingOrderedWait_collisionActiveFree (c := c) hV h r p b (-t) := by
  let J := movingOrderedWait_collisionActiveChart hV h r p b
  let S := movingOrderedWait_collisionActiveEvent V h r p b
  let W (s : ℝ) := collisionActiveRestrictedFree (c := c) (V := V) h r p b s
  have he : (W t).symm = W (-t) := by
    apply LinearIsometryEquiv.ext
    intro v
    apply (W t).injective
    rw [(W t).apply_symm_apply]
    apply Lp.ext
    have hw (s : ℝ) (u : Lp ℂ 2 ((dm (p+b)).restrict S)) :
        ⇑(W s u) =ᵐ[(dm (p+b)).restrict S] fun z =>
          cis (-(s * (freeTotal c.hbar z.1).1 / c.hbar)) * u z := trialPhaseIsometry_ae _ _ u
    filter_upwards [hw t (W (-t) v), hw (-t) v] with z h₁ h₂
    rw [h₁, h₂, ← mul_assoc, collisionCis_inverse, one_mul]
  change ((J.trans (W t)).trans J.symm).symm = (J.trans (W (-t))).trans J.symm
  apply LinearIsometryEquiv.ext
  intro u
  change J.symm ((W t).symm (J u)) = J.symm (W (-t) (J u))
  rw [he]

private theorem collisionOriginalFree_symm (p : ℕ) (t : ℝ) :
    (hardSpectatorOriginalFree c p t).symm = hardSpectatorOriginalFree c p (-t) := by
  let W (s : ℝ) := hardSpectatorOriginalFree c p s
  apply LinearIsometryEquiv.ext
  intro u
  apply (W t).injective
  rw [(W t).apply_symm_apply]
  apply Lp.ext
  filter_upwards [hardSpectatorOriginalFree_ae c p t (W (-t) u), hardSpectatorOriginalFree_ae c p (-t) u]
    with z h₁ h₂
  rw [h₁, h₂, ← mul_assoc, collisionCis_inverse, one_mul]

set_option maxHeartbeats 700000 in
private theorem collisionActiveRestriction_adjoint_free (p b : ℕ) (t : ℝ)
    (u : CollisionActiveL2 V h r p b) :
    (collisionActiveRestriction hV h r p b).adjoint (movingOrderedWait_collisionActiveFree (c := c) hV h r p b t u) =
      hardSpectatorOriginalFree c (p+b) t ((collisionActiveRestriction hV h r p b).adjoint u) := by
  let R := collisionActiveRestriction hV h r p b
  let U := hardSpectatorOriginalFree c (p+b) (-t)
  let W := movingOrderedWait_collisionActiveFree (c := c) hV h r p b (-t)
  have he : R.comp U.toLinearIsometry.toContinuousLinearMap = W.toLinearIsometry.toContinuousLinearMap.comp R :=
    ContinuousLinearMap.ext (collisionActiveRestriction_free (c := c) hV h r p b (-t))
  have hadj := congrArg ContinuousLinearMap.adjoint he
  have hU : U.toLinearIsometry.toContinuousLinearMap.adjoint = U.symm.toLinearIsometry.toContinuousLinearMap :=
    U.adjoint_eq_symm
  have hW : W.toLinearIsometry.toContinuousLinearMap.adjoint = W.symm.toLinearIsometry.toContinuousLinearMap :=
    W.adjoint_eq_symm
  simp only [ContinuousLinearMap.adjoint_comp, hU, hW] at hadj
  have hu := DFunLike.congr_fun hadj u
  change (hardSpectatorOriginalFree c (p+b) (-t)).symm (R.adjoint u) =
    R.adjoint ((movingOrderedWait_collisionActiveFree (c := c) hV h r p b (-t)).symm u) at hu
  rw [collisionOriginalFree_symm, collisionActiveFree_symm, neg_neg] at hu
  exact hu.symm

/-- Restricting an active measured coefficient to its supported bands
preserves strong decay along the original free group. -/
theorem movingOrderedWait_collisionActiveCompress_freeDecay {p q a b : ℕ}
    (T : Lp ℂ 2 (dm (p+a)) →L[ℂ] Lp ℂ 2 (dm (q+b)))
    (hT : ∀ v, Tendsto (fun t => T (hardSpectatorOriginalFree c (p+a) t v)) (cocompact ℝ) (𝓝 0))
    (u : CollisionActiveL2 V h r p a) :
    Tendsto (fun t => movingOrderedWait_collisionActiveCompress hV h r T
      (movingOrderedWait_collisionActiveFree (c := c) hV h r p a t u)) (cocompact ℝ) (𝓝 0) := by
  let R := collisionActiveRestriction hV h r p a
  let S := collisionActiveRestriction hV h r q b
  have ht := (S.continuous.tendsto 0).comp (hT (R.adjoint u))
  rw [map_zero] at ht
  refine ht.congr fun t => ?_
  change S (T (hardSpectatorOriginalFree c (p+a) t (R.adjoint u))) =
    S (T (R.adjoint (movingOrderedWait_collisionActiveFree (c := c) hV h r p a t u)))
  rw [collisionActiveRestriction_adjoint_free]

end QG.Scalar.Fields
