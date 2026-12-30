import QG.Scalar.Scattering.LateTime.Waves.LateIdentityPair
import QG.Scalar.Scattering.LateTime.Waves.LateUniformPairings

/-! Reduction of the four physical pairings at fixed degree.
The identity comparison has no remaining short products below degree six. -/

noncomputable section
namespace QG.Scalar.Scattering.RadialRegistration.Calibrated
open ScalarModel Canonical

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData}
    {f : Factors x} {w : Field x} {z : Residues p f w}
    {W : RadialDelay.Windows} {start : ℝ}

theorem late_identity_low (h : Calibrated p A f W start) (M : Ends z)
    (R : RadialProduct.Data p A f) (hp : LowerClockPrescription R.low)
    (hmap : x.energyMap = f.particle.symm.trans f.radial)
    (hgain : LowerGainOrdinaryRows p A) (hprice : LateOrdinaryRows p A)
    (d : ℕ) (hd : d ≤ 5) :
    ∃ b : ℕ, ∃ H > (0 : ℝ), ∀ r s, 2 ≤ r → 2 ≤ s → r+s = d → LateIdentity M r s b H := by
  apply late_uniform_identity
  intro r s hr hs he
  obtain ⟨q,hq⟩ := h.late_identity_two M R hp hmap hgain hprice hr hs (by omega)
  exact ⟨q,_,hq⟩

theorem late_pairings (h : Calibrated p A f W start) (M : Ends z)
    (R : RadialProduct.Data p A f) (hp : LowerClockPrescription R.low)
    (hmap : x.energyMap = f.particle.symm.trans f.radial)
    (hgain : LowerGainOrdinaryRows p A) (hprice : LateOrdinaryRows p A) (d : ℕ)
    (short : ∀ r s, 3 ≤ r → 3 ≤ s → r+s = d →
      ∃ b H, LateShortProducts p A R.ϑ R.bands r s b H)
    (marks : ∀ r s, 2 ≤ r → 2 ≤ s → r+s = d → ∃ b H, LateMarkedChange M r s b H) :
    ∃ b P : ℝ, 0 < P ∧ UniformDatedEnergyPairings M d b P := by
  refine late_uniform_pairings M d ?_ marks
  intro r s hr hs he
  by_cases h₂ : r = 2 ∨ s = 2
  · obtain ⟨q,hq⟩ := h.late_identity_two M R hp hmap hgain hprice hr hs h₂
    exact ⟨q,_,hq⟩
  · obtain ⟨_,_,hshort⟩ := short r s (by omega) (by omega) he
    obtain ⟨q,hq⟩ := h.late_identity M R hp hmap hgain hprice hr hs hshort
    exact ⟨q,_,hq⟩

end QG.Scalar.Scattering.RadialRegistration.Calibrated
