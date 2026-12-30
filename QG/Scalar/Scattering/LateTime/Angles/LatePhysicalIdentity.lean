import QG.Scalar.Scattering.LateTime.Angles.LateMarkedImages
import QG.Scalar.Scattering.LateTime.Angles.LatePairings
import QG.Scalar.Scattering.LateTime.Waves.LateWaveProducts

/-! All degrees of the unmarked late comparison on the adjusted
generator. The powers are common to every split at a given degree,
before the hard supports, packet families and two dates are chosen. -/

noncomputable section

namespace QG.Scalar.Scattering.SmoothMixedCollision
open ScalarModel Canonical RadialRegistration

variable {c : Constants} {x : Realized c} {A : CollisionData} {τ : ℝ}
    (D : SmoothMixedCollision c A τ) {p : Packets x} {f : Factors x}
    {W : RadialDelay.Windows} {start : ℝ}
    {w : Field x} {z : Residues p f w}

theorem late_short_products (R : RadialProduct.Data p (adjusted A D.adjustment) f)
    (hd : R.bands = canonicalActiveBands)
    (core : FullCollisionCoreBounds p (adjusted A D.adjustment))
    (hp : LowerClockPrescription R.low) (r s : ℕ) (hr : 2 ≤ r) (hs : 2 ≤ s) :
    ∃ b H, LateShortProducts p (adjusted A D.adjustment) R.ϑ R.bands r s b H := by
  rw [hd]
  exact (D.late_physical_steps p R.ϑ _).short core hp.rows hr hs

theorem late_identity_all (M : Ends z)
    (R : RadialProduct.Data p (adjusted A D.adjustment) f)
    (hd : R.bands = canonicalActiveBands)
    (h : Calibrated p (adjusted A D.adjustment) f W start)
    (hp : LowerClockPrescription R.low)
    (hmap : x.energyMap = f.particle.symm.trans f.radial)
    (hgain : LowerGainOrdinaryRows p (adjusted A D.adjustment))
    (hprice : LateOrdinaryRows p (adjusted A D.adjustment)) (d : ℕ) :
    ∃ b : ℕ, ∃ H > (0 : ℝ), ∀ r s, 2 ≤ r → 2 ≤ s → r+s = d → LateIdentity M r s b H := by
  apply late_uniform_identity
  intro r s hr hs _
  obtain ⟨_,_,short⟩ := D.late_short_products R hd h.core hp r s hr hs
  obtain ⟨q,hq⟩ := h.late_identity M R hp hmap hgain hprice hr hs short
  exact ⟨q,_,hq⟩

end QG.Scalar.Scattering.SmoothMixedCollision
