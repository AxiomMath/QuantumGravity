import QG.Scalar.Scattering.LateTime.Angles.LatePhysicalIdentity

/-! Stationary and dated estimates on the given measured ends. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Integration.Marked

open ScalarModel Boson Canonical
open Scattering Scattering.RadialRegistration

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000

variable {c : Constants} {A : CollisionData} {ρ : ℝ} (D : SmoothMixedCollision c A ρ)
    {x : Realized c} {f : Factors x} {w : Field x} {p : Packets x} {z : Residues p f w}
    (M : Ends z) {W : RadialDelay.Windows} {start : ℝ}
    (hcal : Calibrated p (adjusted A D.adjustment) f W start)
    (R : RadialProduct.Data p (adjusted A D.adjustment) f)
    (hp : LowerClockPrescription R.low)
    (hmap : x.energyMap = f.particle.symm.trans f.radial)
    (hgain : LowerGainOrdinaryRows p (adjusted A D.adjustment))
    (hprice : LateOrdinaryRows p (adjusted A D.adjustment))

include hcal hp hmap hgain hprice

/-- The physical bands on this lower prescription pay for every short
product. The exponents precede the supports, packet families and dates. -/
theorem late_stationary_and_identity (hbands : R.bands = canonicalActiveBands) :
    (∀ d ≥ 4, ∃ b : ℝ, ∀ r s, 2 ≤ r → 2 ≤ s → r + s = d →
      ∀ U : Set (Shell r), ∀ V : Set (Shell s), Hard U V →
        ∃ B : ℝ, ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ u v, supported U u → supported V v →
          Integrable (contraction (treeEntry c) (symmetrize u) (symmetrize v)) (p.measure r s) ∧
          hardError M none none u v a none ≤ B * a^d * (1 + |Real.log a|)^b *
            normSector (cartesian c u) * normSector (cartesian c v)) ∧
    (∀ d, ∃ b : ℕ, ∃ H > (0 : ℝ), ∀ r s, 2 ≤ r → 2 ≤ s → r + s = d →
      LateIdentity M r s b H) :=
  ⟨hcal.core.hardError_undated_installed hcal.generator hp.ordinary D.solution.chargePrice M,
    D.late_identity_all M R hbands hcal hp hmap hgain hprice⟩

/-- The change of marks is the last estimate on these measured ends. -/
theorem late_hard_and_pairings (hbands : R.bands = canonicalActiveBands)
    (marks : ∀ r s, 2 ≤ r → 2 ≤ s → ∃ b H, LateMarkedChange M r s b H) :
    HardEstimates M ∧ ∀ d ≥ 4, ∃ b P : ℝ, 0 < P ∧ UniformDatedEnergyPairings M d b P := by
  have hDated : ∀ d ≥ 4, ∃ b P : ℝ, 0 < P ∧ UniformDatedEnergyPairings M d b P :=
    fun d _ => hcal.late_pairings M R hp hmap hgain hprice d
      (fun r s hr hs _ => D.late_short_products R hbands hcal.core hp r s (by omega) (by omega))
      (fun r s hr hs _ => marks r s hr hs)
  exact ⟨hcal.core.hardEstimates_of_installedPairings hcal.generator hp.ordinary
    D.solution.chargePrice M hDated, hDated⟩

end QG.Scalar.Integration.Marked
