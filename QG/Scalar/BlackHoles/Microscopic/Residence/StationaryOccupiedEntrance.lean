import QG.Scalar.BlackHoles.Microscopic.Residence.StationaryEntranceRows

/-! The occupied entrance and the original basis fit one first-hit menu. -/

noncomputable section

open Filter QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open scoped Classical Topology

namespace QG.Scalar.Microscopic

/-- The actual complex occupied entrance supplies a unit half-net.
Its isometric image together with every microscopic basis direction
has the cardinality required by both first-hit tests. The entropy
margin is uniform in the embedding and the finite-dimensional
occupied Hilbert space. -/
theorem eventually_exists_occupiedEntranceRows {δ ρ a : ℝ}
    (hδ : 0 < δ) (hρ : 0 < ρ) (ha : 0 < a) :
    ∀ᶠ j : ℕ in atTop, ∀ s : IdleLaw.Setting, s.1 = j →
      ∀ (d : Mesh s) (m : ℕ) (entropy : ℝ) (V : Hilbert)
        [FiniteDimensional ℂ V.E] [Nontrivial V.E],
      ρ ≤ d.rate → a * r j ≤ mass s m →
      (Module.finrank ℂ V.E : ℝ) ≤ Real.exp entropy →
      entropy + δ * (r j)^2 ≤ d.rate * mass s m ^ 2 →
      ∀ e : Iso V (Dits (dimension d m)),
      ∃ Q : Finset V.E, Q.Nonempty ∧
        (∀ u ∈ Q, ‖u‖ = 1) ∧
        (∀ v : V.E, ‖v‖ = 1 → ∃ u ∈ Q, ‖v-u‖ ≤ 1/2) ∧
        (∀ i : Q ⊕ Fin (dimension d m), ‖entranceTestRows (fun u : Q => e u) i‖ = 1) ∧
        (Fintype.card (Q ⊕ Fin (dimension d m)) : ℝ) ≤ (dimension d m : ℝ) *
          Real.exp ((dimension d m : ℝ) * (r j ^ (-6 : ℝ) * stationaryResidenceThreshold (r j)) / 32) := by
  have hR : Tendsto r atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  filter_upwards [eventually_entranceTestRows_budget (half_pos hδ) hρ ha,
    hR.eventually_ge_atTop (max 1 (2 * Real.log 2 / δ))] with
    j hj hsize s hs d m entropy V hfinite hnontrivial hr hm hrank hgap e
  let : NormedSpace ℝ V.E := NormedSpace.restrictScalars ℝ ℂ V.E
  let : IsScalarTower ℝ ℂ V.E := IsScalarTower.restrictScalars ℝ ℂ V.E
  let k := Module.finrank ℝ V.E
  have hk : k = 2 * Module.finrank ℂ V.E := by
    change Module.finrank ℝ V.E = _
    rw [← Module.finrank_mul_finrank ℝ ℂ V.E, Complex.finrank_real_complex]
  have hk' : (k : ℝ) ≤ Real.exp (entropy + Real.log 2) := by
    rw [hk, Nat.cast_mul, Nat.cast_ofNat, Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2),
      mul_comm]
    exact mul_le_mul_of_nonneg_right hrank (by norm_num)
  have hR₁ : 1 ≤ r j := (le_max_left _ _).trans hsize
  have hlog : Real.log 2 ≤ (δ / 2) * r j ^ 2 := by
    have h := (div_le_iff₀ hδ).mp ((le_max_right _ _).trans hsize)
    linarith [mul_le_mul_of_nonneg_left (le_self_pow₀ hR₁ (by norm_num : (2 : ℕ) ≠ 0)) hδ.le]
  obtain ⟨Q, hQ, hc, hnorm, hnet⟩ := exists_residenceHalfNet V.E
  refine ⟨Q, hQ, hnorm, hnet, ?_, ?_⟩
  · exact entranceTestRows_norm (fun u => by simpa only [LinearIsometry.norm_map] using hnorm u u.property)
  · rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_coe, Nat.cast_add]
    refine (add_le_add (Nat.cast_le.mpr hc) le_rfl).trans ?_
    exact hj s hs d m k (entropy + Real.log 2) hr hm hk' (by linarith only [hgap, hlog])

end QG.Scalar.Microscopic
