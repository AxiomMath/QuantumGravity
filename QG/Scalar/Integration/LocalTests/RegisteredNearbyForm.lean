import QG.Scalar.Integration.LocalTests.RegisteredNearbyAppend

/-! The nearby position form separates into its active block and the
exact occupied spectator inner product on an ordered product port. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace ComplexConjugate

namespace QG.Scalar.Integration.RegisteredNearby

open ScalarModel Scattering Canonical.RadialDelay
open private positionCoord momentumCoord toShell toShell_preserving from QG.Canonical.RadialDelay
open private momentumCoord_ae from QG.Scalar.Scattering.Delay.DelayFockTransfer

set_option autoImplicit false

private theorem positionCoord_inner_number {c : Constants} (x : Realized c)
    (q : ℕ) (v y : x.H.E) :
    (∑ t : Spins q, ⟪positionCoord x t v, positionCoord x t y⟫_ℂ) =
      ⟪v, x.F.number.P {(q : ℝ)} y⟫_ℂ := by
  let P := x.F.number.P {(q : ℝ)}
  have hWave : x.F.wave q (P y) =ᵐ[volume] x.F.wave q y := by
    filter_upwards [x.F.count {(q : ℝ)} (measurableSet_singleton _) q y] with k hk
    simpa using hk
  have hZero (j : ℕ) (hj : j ≠ q) :
      sectorInner (x.F.wave j v) (x.F.wave j (P y)) = 0 := by
    have h : x.F.wave j (P y) =ᵐ[volume] 0 := by
      filter_upwards [x.F.count {(q : ℝ)} (measurableSet_singleton _) j y] with k hk
      simpa [hj] using hk
    rw [Boson.sectorInner_congr EventuallyEq.rfl h]
    simp [sectorInner]
  have hCount := (x.F.inner v (P y)).unique (hasSum_single q hZero)
  change _ = ⟪v, P y⟫_ℂ
  rw [hCount, Boson.sectorInner_congr EventuallyEq.rfl hWave]
  have hIso (t : Spins q) :
      ⟪positionCoord x t v, positionCoord x t y⟫_ℂ =
        ⟪momentumCoord x t v, momentumCoord x t y⟫_ℂ := by
    let F := (Lp.fourierTransformₗᵢ (Position q) ℂ).symm
    let C := Lp.compMeasurePreservingₗᵢ ℂ toShell (toShell_preserving q) (p := 2) (E := ℂ)
    change ⟪F (C (momentumCoord x t v)), F (C (momentumCoord x t y))⟫_ℂ = _
    rw [F.inner_map_map, C.inner_map_map]
  simp_rw [hIso, L2.inner_def]
  rw [← integral_finsetSum]
  · apply integral_congr_ae
    filter_upwards [ae_all_iff.mpr (fun t : Spins q => momentumCoord_ae x t v),
      ae_all_iff.mpr (fun t : Spins q => momentumCoord_ae x t y)] with k hv hy
    exact Finset.sum_congr rfl fun t _ => by
      rw [hv t, hy t, RCLike.inner_apply, mul_comm]
  · intro t _
    exact L2.integrable_inner (𝕜 := ℂ) _ _

/-- On the ordered product port the nearby form acts on the active
tuple, while the complete spectator sum is the exact number cut. -/
theorem nearbyProduct_form {c : Constants} (x : Realized c) (g : Bump) (D : ℝ)
    {p q : ℕ} (A B : Spins (p + q) → Lp ℂ 2 (volume : Measure (Position (p + q))))
    (u v w y : x.H.E)
    (hA : ∀ (s : Spins p) (t : Spins q),
      ∀ᵐ z ∂((volume : Measure (Position p)).prod (volume : Measure (Position q))),
        A (Fin.append s t) (positionAppend p q z) =
          positionCoord x s u z.1 * positionCoord x t v z.2)
    (hB : ∀ (s : Spins p) (t : Spins q),
      ∀ᵐ z ∂((volume : Measure (Position p)).prod (volume : Measure (Position q))),
        B (Fin.append s t) (positionAppend p q z) =
          positionCoord x s w z.1 * positionCoord x t y z.2) :
    (∑ i : Spins (p + q), ⟪A i, nearbyMultiplier c g D (trialAnnularPattern p q) (B i)⟫_ℂ) =
      ⟪u, nearbySector x g p D w⟫_ℂ * ⟪v, x.F.number.P {(q : ℝ)} y⟫_ℂ := by
  have hPair (s : Spins p) (t : Spins q) :
      ⟪A (Fin.append s t), nearbyMultiplier c g D (trialAnnularPattern p q) (B (Fin.append s t))⟫_ℂ =
        ⟪positionCoord x s u, nearbyMultiplier c g D Finset.univ (positionCoord x s w)⟫_ℂ *
          ⟪positionCoord x t v, positionCoord x t y⟫_ℂ := by
    rw [L2.inner_def, L2.inner_def, L2.inner_def, ← integral_prod_mul]
    rw [← (positionAppend_preserving p q).integral_comp']
    have hNear := (positionAppend_preserving p q).quasiMeasurePreserving.ae_eq_comp
      (nearbyMultiplier_ae c g D (trialAnnularPattern p q) (B (Fin.append s t)))
    have hActive :=
      (Measure.quasiMeasurePreserving_fst (ν := (volume : Measure (Position q)))).ae_eq_comp
        (nearbyMultiplier_ae c g D Finset.univ (positionCoord x s w))
    apply integral_congr_ae
    filter_upwards [hA s t, hB s t, hNear, hActive] with z ha hb hn hs
    simp only [Function.comp_apply] at hn hs
    rw [ha, hn, hb, nearbyWeight_append, hs]
    simp only [RCLike.inner_apply, map_mul]
    ring
  let e : Spins p × Spins q ≃ Spins (p + q) := Fin.appendEquiv p q
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  calc
    _ = ∑ s : Spins p, ∑ t : Spins q,
        ⟪positionCoord x s u, nearbyMultiplier c g D Finset.univ (positionCoord x s w)⟫_ℂ *
          ⟪positionCoord x t v, positionCoord x t y⟫_ℂ :=
      Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => hPair s t
    _ = _ := by
      rw [← Finset.sum_mul_sum, ← nearbySector_inner, positionCoord_inner_number]

end QG.Scalar.Integration.RegisteredNearby
