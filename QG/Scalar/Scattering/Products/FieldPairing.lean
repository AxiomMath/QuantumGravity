import QG.Scalar.Scattering.PairComparison.PairComparisonWaves
import QG.Scalar.Scattering.Collision.Generators.CollisionCharge

/-! Exact spectral identities for the one- and two-date field pairings. -/

noncomputable section

open scoped InnerProductSpace

namespace QG.Scalar.Scattering

open ScalarModel Recognition

/-- Transport the physical charge test and put each vector at its own free date. -/
theorem field_pairing {c : Constants} (x : Realized c) {A : Four → ℂ}
    (hA : IsBoundedBorel A) (s t : ℝ) (u v : x.H.E) :
    ⟪v, x.C.charge.bounded A (x.wait (t-s) u)⟫_ℂ =
      ⟪x.F.free (-t) (x.energyMap v), x.F.charge.bounded A (x.F.free (-s) (x.energyMap u))⟫_ℂ := by
  let U (r : ℝ) := Spectral.translations x.F.charge c.hbar (-r, 0)
  have hFree (r : ℝ) (z : x.H.E) : U r z = x.F.free r z :=
    Spectral.translations_time x.F r z
  have hComm (z : x.H.E) : U (-t) (x.F.charge.bounded A z) =
      x.F.charge.bounded A (U (-t) z) := by
    simp only [U, Spectral.translations_spectral]
    rw [boundedMul _ (charBB _ _) hA, boundedMul _ hA (charBB _ _), mul_comm]
  have hDates (z : x.H.E) : U (-t) (U (t-s) z) = U (-s) z := by
    have hTime : ((-(-t), 0) : Four) + (-(t-s), 0) = (-(-s), 0) := by
      refine Prod.ext ?_ ?_
      · change -(-t) + -(t-s) = -(-s)
        ring
      · exact zero_add _
    simp only [U, Spectral.translations_add, hTime]
  calc
    _ = ⟪x.energyMap v, x.energyMap (x.C.charge.bounded A (x.wait (t-s) u))⟫_ℂ :=
      (x.energyMap.inner_map_map _ _).symm
    _ = ⟪x.energyMap v, x.F.charge.bounded A (U (t-s) (x.energyMap u))⟫_ℂ := by
      rw [Spectral.transportBounded x.Q.charges hA, wait_energyMap, hFree]
    _ = ⟪U (-t) (x.energyMap v), U (-t) (x.F.charge.bounded A (U (t-s) (x.energyMap u)))⟫_ℂ :=
      ((U (-t)).inner_map_map _ _).symm
    _ = _ := by rw [hComm, hDates, hFree, hFree]

/-- Across any bounded charge test, the two collision half-phases combine
to the full collision phase. -/
theorem field_pairing_limit {c : Constants} {x : Realized c}
    {p : Packets x} {D : CollisionData} {full : Bool} (h : GeneratorLaw p D full)
    {A : Four → ℂ} (hA : IsBoundedBorel A) (u v : x.H.E) :
    ⟪collision x (-1/2) v, x.F.charge.bounded A (collision x (1/2) u)⟫_ℂ =
      ⟪v, x.F.charge.bounded A (collision x 1 u)⟫_ℂ := by
  have hPhase : collision x (-1/2) (collision x 1 u) = collision x (1/2) u := by
    rw [collision_add]
    norm_num
  rw [← hPhase]
  let U := collisionUnitary x (-1/2)
  change ⟪U v, x.F.charge.bounded A (U (collision x 1 u))⟫_ℂ = _
  rw [← Spectral.transportBounded (collision_charge h (-1/2)) hA]
  exact U.inner_map_map _ _

/-- Transport the one-date field comparison with a prescribed spectral vector. -/
theorem field_single_pairing {c : Constants} (x : Realized c) (t : ℝ)
    (u v w : x.H.E) :
    ⟪v, x.wait (-t) u - x.energyMap.symm w⟫_ℂ =
      ⟪x.energyMap v, x.F.free (-t) (x.energyMap u) - w⟫_ℂ := by
  rw [← x.energyMap.inner_map_map v (x.wait (-t) u - x.energyMap.symm w),
    map_sub, wait_energyMap, LinearIsometryEquiv.apply_symm_apply]

end QG.Scalar.Scattering
