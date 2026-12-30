import QG.Scalar.Scattering.LateTime.Waves.LateIdentityArm
import QG.Scalar.Scattering.LateTime.Waves.LateArmPair
import QG.Scalar.Scattering.LateTime.Angles.LatePhysicalIdentity

/-! Apply the independent-date comparison on the actual adjusted
collision. The entire identity arm is supplied by the physical
prescription at every arity. -/

noncomputable section

namespace QG.Scalar.Scattering.SmoothMixedCollision
open ScalarModel Canonical RadialRegistration

variable {c : Constants} {x : Realized c} {A : CollisionData} {τ : ℝ}
    (D : SmoothMixedCollision c A τ) {p : Packets x} {f : Factors x}
    {W : RadialDelay.Windows} {start : ℝ}
    {w : Field x} {z : Residues p f w}

theorem late_arms (M : Ends z) (R : RadialProduct.Data p (adjusted A D.adjustment) f)
    (hd : R.bands = canonicalActiveBands) (h : Calibrated p (adjusted A D.adjustment) f W start)
    (hp : LowerClockPrescription R.low)
    (hmap : x.energyMap = f.particle.symm.trans f.radial)
    (hgain : LowerGainOrdinaryRows p (adjusted A D.adjustment))
    (hprice : LateOrdinaryRows p (adjusted A D.adjustment)) :
    (∀ n ≥ 2, ∀ d, LateArmControl M n d false) ∧
    ∀ (r s : ℕ), 2 ≤ r → 2 ≤ s →
      LateArmControl M r (r+s) true → LateArmControl M s (r+s) true →
      ∃ H, LateMarkedChange M r s 0 H := by
  have hstep (L : ℕ) : LateWaveSteps p (adjusted A D.adjustment) R.ϑ R.bands L := by
    rw [hd]
    exact D.late_physical_steps p R.ϑ L
  have hi (n : ℕ) (hn : 2 ≤ n) (d : ℕ) : LateArmControl M n d false :=
    late_identity_arm M R hp h hmap hgain hprice hstep hn d
  exact ⟨hi, fun r s hr hs => late_arm_change (hi r hr _) (hi s hs _)⟩

end QG.Scalar.Scattering.SmoothMixedCollision
