import QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftFlight

/-! An inverse graph bound controls filtered outputs from high-energy inputs. -/

noncomputable section

open Set
open scoped InnerProductSpace

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Recognition QG.Spectral
open private softFlight_high_tail from QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftFlight

set_option autoImplicit false

/-- Transfer the input spectral tail to the adjoint of the filtered unitary. -/
theorem broad_dual_graph {H : Hilbert} (E : Spectrum H)
    (U : Unitary H H) (hU : ScalarModel.GraphControl E U.symm) (p : ℝ) (hp : 0 ≤ p) :
    ∃ q ≥ (0 : ℝ), ∃ C > (0 : ℝ),
      ∀ {f : ℝ → ℂ}, IsBoundedBorel f → ∀ {K : ℝ}, 0 ≤ K →
        (∀ v, E.graphBound q (E.bounded (star f) v) (K * ‖v‖)) →
        ∀ {A : ℝ}, 0 < A → ∀ u, E.P (Ioi A) u = u →
          ‖E.bounded f (U u)‖ ≤ (1+A)^(-p) * (C*K) * ‖u‖ := by
  obtain ⟨q, C, hq, hC, hControl⟩ := hU p hp
  refine ⟨q, hq, C, hC, ?_⟩
  intro f hf K hK hGraph A hA u hu
  let v := E.bounded f (U u)
  change ‖v‖ ≤ _
  by_cases hv : v = 0
  · rw [hv, norm_zero]
    positivity
  let w := U.symm (E.bounded (star f) v)
  obtain ⟨z, ⟨hz, hValue⟩, hzNorm⟩ := hGraph v
  obtain ⟨y, hy, hyNorm⟩ := hControl ⟨_, hz⟩
  rw [hValue] at hyNorm
  have hTail : ‖E.P (Ioi A) w‖ ≤ (1+A)^(-p) * (C*K) * ‖v‖ := by
    calc
      _ ≤ (1+A)^(-p) * ‖y‖ := softFlight_high_tail E hp hA.le hy
      _ ≤ (1+A)^(-p) * (C * (K * ‖v‖)) :=
        mul_le_mul_of_nonneg_left
          (hyNorm.trans (mul_le_mul_of_nonneg_left hzNorm hC.le)) (by positivity)
      _ = _ := by ring
  have hPair : ⟪v, v⟫_ℂ = ⟪E.P (Ioi A) w, u⟫_ℂ := by
    calc
      _ = ⟪E.bounded (star f) v, U u⟫_ℂ := by
        rw [← boundedAdj E hf, ContinuousLinearMap.adjoint_inner_left]
      _ = ⟪w, u⟫_ℂ := by
        rw [← U.inner_map_map w u]
        simp only [w, LinearIsometryEquiv.apply_symm_apply]
      _ = _ := by
        rw [← (E.P (Ioi A)).adjoint_inner_right, (E.symm _ measurableSet_Ioi).adjoint_eq, hu]
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hv)
  calc
    ‖v‖ * ‖v‖ = ‖⟪v, v⟫_ℂ‖ := by
      rw [inner_self_eq_norm_sq_to_K, norm_pow]
      change ‖v‖ * ‖v‖ = ‖((‖v‖ : ℝ) : ℂ)‖ ^ 2
      rw [Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), pow_two]
    _ = ‖⟪E.P (Ioi A) w, u⟫_ℂ‖ := by rw [hPair]
    _ ≤ ‖E.P (Ioi A) w‖ * ‖u‖ := norm_inner_le_norm _ _
    _ ≤ ((1+A)^(-p) * (C*K) * ‖v‖) * ‖u‖ :=
      mul_le_mul_of_nonneg_right hTail (norm_nonneg _)
    _ = _ := by ring

end QG.Scalar.Dynamics.Radiation
