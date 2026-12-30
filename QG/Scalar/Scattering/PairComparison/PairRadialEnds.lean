import QG.Scalar.Scattering.LowerClock.LowerClockDataEnds
import QG.Scalar.Scattering.Radial.RadialProductAssembly
import QG.Scalar.Scattering.UpperClock.Operators.UpperInsertionIdentification

/-! The separate pair fit uses the canonical six factors with the two
lower flows of the pair prescription. -/

noncomputable section

namespace QG.Scalar.Scattering

open ScalarModel Canonical RadialDelay RadialGroup Recognition

open private collisionOn_complement_mul collision_preserves_power_domains
  from QG.Scalar.Scattering.Radial.RadialProductEnds

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData}
  {M : UpperMesh} {ϑ : LogMass.Cutoff} {d : Design c M} {V : CellReserve.Data x M ϑ}

/-- The pulse acts first, followed by the fit, the lower shift and
insertion, the frame exchange and the upper insertion. -/
def pairRadialProduct (p : Packets x) (A : CollisionData)
    (shift insert : Flow x) (U : UpperClock.Data d V) : Unitary x.H x.H :=
  (((((delayCanonicalPulse p A d ϑ).apply.trans U.fit.map).trans (shift.run 1)).trans
    (insert.run 1)).trans U.frame.swap).trans (U.insert.run 1)

/-- The lower and upper insertions act on complementary energy
projections at each free end. Their product is the collision half-phase
for the pair generator, with the opposite phase for the inverse. -/
theorem pairRadialEnds (g : GeneratorLaw p A false) (hA : A.ratio = ratio)
    (shift insert : Flow x) (U : UpperClock.Data d V) {f : Factors x}
    (hproduct : f.radial = pairRadialProduct p A shift insert U)
    (hshiftLow : ∀ v, LowerClock.low x (c.mass * M.B) (shift.run 1 v - v) = shift.run 1 v - v)
    (hinsertLow : ∀ v, LowerClock.low x (c.mass * M.B) (insert.run 1 v - v) = insert.run 1 v - v)
    (hshift : ∀ out, translates x (shift.run 1) out 1)
    (hinsert : ∀ out, let q : ℝ := if out then -1/2 else 1/2
      translates x (insert.run 1) out
        (RadialProduct.collisionOn (LowerClock.low x (c.mass * M.B)) (collision x q))) :
    RadialEnds f := by
  intro out
  let q : ℝ := if out then -1/2 else 1/2
  let P := LowerClock.low x (c.mass * M.B)
  let K := collision x q
  have hB : 0 ≤ c.mass * M.B := mul_nonneg (planck_pos c).le M.low.le
  have hpulse := delayCanonicalPulse_uniformTranslateGraphBound p A d ϑ out
  have hfit := U.fit.ends out
  have hs := lowerClock_uniformTranslateGraphBound hB _ hshiftLow out
  have hi := lowerClock_uniformTranslateGraphBound hB _ hinsertLow out
  have hframe := U.swap_uniformTranslateGraphBounds out
  have hupper := U.insert_uniformTranslateGraphBounds out
  have h₁ := translates_trans_controlled
    (delayCanonicalPulse_trivialEnds p A d ϑ out).1 hfit.1 hpulse.1
    (uniformTranslateGraphBound_of_identity_translate U.fit.map out hfit.1)
  have h₂ := translates_trans_controlled h₁.1 (hshift out) h₁.2 hs
  have h₃ := translates_trans_controlled h₂.1 (hinsert out) h₂.2 hi
  have h₄ := translates_trans_controlled h₃.1 (U.swap_trivialEnds out).1 h₃.2 hframe.1
  have h₅ := translates_trans_controlled h₄.1 (U.insert_translates_prescribed g hA out)
    h₄.2 hupper.1
  have hP : P * P = P := by
    unfold P LowerClock.low
    rw [← x.F.energy.inter _ _ measurableSet_Ioo measurableSet_Ioo, Set.inter_self]
  have hPK : Commute P K := by
    apply ContinuousLinearMap.ext
    intro v
    exact ((collision_energy g q) _ measurableSet_Ioo v).symm
  have hforward : translates x f.radial out K := by
    rw [hproduct]
    have h := h₅.1
    simp only [one_mul, mul_one] at h
    change translates x (pairRadialProduct p A shift insert U) out
      (RadialProduct.collisionOn (1 - P) K * RadialProduct.collisionOn P K) at h
    rwa [collisionOn_complement_mul P K hP hPK] at h
  have hreverse : UniformTranslateGraphBound x f.radial.symm out := by
    rw [hproduct]
    simp only [pairRadialProduct, LinearIsometryEquiv.symm_trans]
    exact hupper.2.trans (hframe.2.trans
      ((lowerClock_uniformTranslateGraphBound hB _
        (lowerClock_displacement_symm _ hinsertLow) out).trans
        ((lowerClock_uniformTranslateGraphBound hB _
          (lowerClock_displacement_symm _ hshiftLow) out).trans
          ((uniformTranslateGraphBound_of_identity_translate U.fit.map.symm out hfit.2).trans
            hpulse.2))))
  refine ⟨hforward, translates_symm hforward ?_ hreverse
    (collision_preserves_power_domains (-q) (collision_energy g (-q)))⟩
  intro v
  change collision x q (collision x (-q) v) = v
  rw [collision_add, add_neg_cancel]
  change x.K.bounded (wave 0) v = v
  rw [waveZero, boundedOne]

end QG.Scalar.Scattering
