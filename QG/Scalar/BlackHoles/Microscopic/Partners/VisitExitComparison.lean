import QG.Scalar.BlackHoles.Microscopic.Partners.VisitExit

/-! Quantitative comparison of two strong exits from an outgoing
prefix and the remaining norm outside the empty body. -/

noncomputable section

open Filter QG.ScalarModel QG.ScalarModel.Null
open scoped InnerProductSpace Topology

namespace QG.Scalar.Microscopic

open private extraction extraction_insert extraction_norm_le iterate_unitary_norm
  unitaryOp_pow_apply visitExitAt_step_le from QG.Scalar.BlackHoles.Microscopic.Partners.VisitExit

variable {K H : Hilbert} (U V : Unitary K K) (S : Unitary H H) (E : Iso H K)

private theorem liveResidual_norm_le (v : K.E) : ‖liveResidual E v‖ ≤ ‖v‖ := by
  let w := extraction E v
  have h : ⟪E w, liveResidual E v⟫_ℂ = 0 := by
    change ⟪E w, v - E w⟫_ℂ = 0
    rw [inner_sub_right]
    change ⟪E.toContinuousLinearMap w, v⟫_ℂ - ⟪E.toContinuousLinearMap w, E w⟫_ℂ = 0
    rw [← E.toContinuousLinearMap.adjoint_inner_right, ← E.toContinuousLinearMap.adjoint_inner_right,
      extraction_insert]
    exact sub_self _
  have hv : E w + liveResidual E v = v := by
    change E w + (v - E w) = v
    abel
  have hs := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ h
  rw [hv] at hs
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    (by linarith only [hs, sq_nonneg ‖E w‖])

/-- Once the empty projection of a reached vector propagates freely,
the norm of its unexited component can only decrease. -/
theorem liveResidual_iterate_le (v : K.E) (k : ℕ)
    (h : U^[k] (E (extraction E v)) = E (S^[k] (extraction E v))) :
    ‖liveResidual E (U^[k] v)‖ ≤ ‖liveResidual E v‖ := by
  let R : K.E →L[ℂ] K.E := 1 - projector E
  have hR (w : K.E) : R w = liveResidual E w := rfl
  have hE (w : H.E) : R (E w) = 0 := by
    rw [hR, liveResidual, extraction_insert, sub_self]
  have hw : R (U^[k] (E (extraction E v))) = 0 := by rw [h, hE]
  have he : R (U^[k] v) = R (U^[k] (liveResidual E v)) := by
    have hmap : U^[k] (v - E (extraction E v)) = U^[k] v - U^[k] (E (extraction E v)) := by
      simp only [← unitaryOp_pow_apply U k, map_sub]
    rw [liveResidual, hmap, map_sub, hw, sub_zero]
  rw [← hR, he, hR]
  exact (liveResidual_norm_le E _).trans_eq (iterate_unitary_norm U k _)

/-- The strong exit differs from the finite extraction by at most the
remaining body norm once the extracted component propagates freely. -/
theorem visitExitAt_error_le (out : K.E → H.E) (v : K.E) (n : ℕ)
    (hout : Tendsto (fun m => visitExitAt U S E m v) atTop (𝓝 (out v)))
    (hfree : ∀ k : ℕ,
      U^[k] (E (extraction E (U^[n] v))) = E (S^[k] (extraction E (U^[n] v)))) :
    ‖out v - visitExitAt U S E n v‖ ≤ ‖liveResidual E (U^[n] v)‖ := by
  have hlim : Tendsto (fun k : ℕ => visitExitAt U S E (k + n) v) atTop (𝓝 (out v)) :=
    hout.comp (tendsto_add_atTop_nat n)
  rw [← dist_eq_norm]
  exact le_of_tendsto' (hlim.dist tendsto_const_nhds) (fun k => visitExitAt_step_le U S E v n k (hfree k))

private theorem visitExitAt_change_le (v : K.E) (n : ℕ) :
    ‖visitExitAt U S E n v - visitExitAt V S E n v‖ ≤ ‖U^[n] v - V^[n] v‖ := by
  rw [visitExitAt_apply, visitExitAt_apply, ← unitaryOp_pow_apply S.symm n,
    ← unitaryOp_pow_apply S.symm n, ← map_sub, unitaryOp_pow_apply, iterate_unitary_norm, ← map_sub]
  exact extraction_norm_le E _

/-- A comparison at one outgoing prefix bounds both the strong-exit
difference and every subsequent unexited component. Only one of the
two walks needs a quantitative residual estimate at the prefix. -/
theorem visitExits_compare_of_prefix (outU outV : K.E → H.E) (v : K.E) (n : ℕ)
    (hU : Tendsto (fun m => visitExitAt U S E m v) atTop (𝓝 (outU v)))
    (hV : Tendsto (fun m => visitExitAt V S E m v) atTop (𝓝 (outV v)))
    (hfreeU : ∀ k : ℕ,
      U^[k] (E (extraction E (U^[n] v))) = E (S^[k] (extraction E (U^[n] v))))
    (hfreeV : ∀ k : ℕ,
      V^[k] (E (extraction E (V^[n] v))) = E (S^[k] (extraction E (V^[n] v))))
    {ε δ : ℝ} (hprefix : ‖U^[n] v - V^[n] v‖ ≤ ε)
    (hresidual : ‖liveResidual E (V^[n] v)‖ ≤ δ) :
    ‖outU v - outV v‖ ≤ 2 * (ε + δ) ∧
    ∀ m ≥ n, ‖liveResidual E (V^[m] v)‖ ≤ δ ∧ ‖liveResidual E (U^[m] v)‖ ≤ ε + δ := by
  let R : K.E →L[ℂ] K.E := 1 - projector E
  have hR (w : K.E) : R w = liveResidual E w := rfl
  have hu : ‖liveResidual E (U^[n] v)‖ ≤ ε + δ := by
    rw [← hR] at hresidual ⊢
    have hdiff : ‖R (U^[n] v) - R (V^[n] v)‖ ≤ ε := by
      rw [← map_sub, hR]
      exact (liveResidual_norm_le E _).trans hprefix
    exact (norm_le_insert' (R (U^[n] v)) (R (V^[n] v))).trans
      ((add_le_add hresidual hdiff).trans_eq (add_comm δ ε))
  have h₁ := (visitExitAt_error_le U S E outU v n hU hfreeU).trans hu
  have h₂ := (visitExitAt_change_le U V S E v n).trans hprefix
  have h₃ := (visitExitAt_error_le V S E outV v n hV hfreeV).trans hresidual
  refine ⟨?_, fun m hm => ?_⟩
  · have hd := dist_triangle4 (outU v) (visitExitAt U S E n v) (visitExitAt V S E n v) (outV v)
    rw [dist_comm (visitExitAt V S E n v) (outV v)] at hd
    simp only [dist_eq_norm] at hd
    linarith only [hd, h₁, h₂, h₃]
  · have he : m = (m - n) + n := (Nat.sub_add_cancel hm).symm
    constructor
    · rw [he, Function.iterate_add_apply]
      exact (liveResidual_iterate_le V S E _ (m - n) (hfreeV _)).trans hresidual
    · rw [he, Function.iterate_add_apply]
      exact (liveResidual_iterate_le U S E _ (m - n) (hfreeU _)).trans hu

end QG.Scalar.Microscopic
