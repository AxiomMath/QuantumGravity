import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateMarkedWeylDensity
import QG.Scalar.Integration.Operations.Admission

/-! Strong differentiation of an evolution after adjoining a spectator. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Recognition QG.Witness
open private splitLeftHom splitLeft_strong from QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateMarkedWeylDensity

set_option autoImplicit false

/-- Adjoining a spectator preserves a strong unitary derivative with a
uniformly bounded generator, and lifts that generator on the same leg. -/
theorem stationCopyDerivative {H K Y : Hilbert} (J₀ : Split H K Y)
    (U : ℝ → Unitary H H) (G : ℝ → Op H) {M : ℝ}
    (hM : 0 ≤ M) (hb : ∀ t, ‖G t‖ ≤ M)
    (hU : ∀ s v, HasDerivAt (fun r => U r v) (G s (U s v)) s) :
    let V := fun s => QG.Scalar.Integration.splitUnitary J₀ (U s) (LinearIsometryEquiv.refl ℂ _)
    (∀ s, unitaryOp (V s) = J₀.left.pull (unitaryOp (U s))) ∧
    ∀ s v, HasDerivAt (fun r => V r v) (J₀.left.pull (G s) (V s v)) s := by
  intro V
  have hV (s : ℝ) : unitaryOp (V s) = J₀.left.pull (unitaryOp (U s)) := by
    apply onTotal (pairTotal J₀)
    rintro ⟨a, b⟩
    rw [J₀.first]
    exact QG.Scalar.Integration.splitUnitary_pair J₀ (U s) (LinearIsometryEquiv.refl ℂ _) a b
  refine ⟨hV, fun s v => ?_⟩
  let Q (r : ℝ) : Op H := (↑((r - s)⁻¹) : ℂ) • (unitaryOp (U r) - unitaryOp (U s))
  have hSlope (r : ℝ) (a : H.E) : Q r a = slope (fun t => U t a) s r := by
    simp only [Q, smul_apply, sub_apply, Complex.coe_smul, slope_def_module]
    rfl
  have hBound (r : ℝ) : ‖Q r‖ ≤ M := by
    apply ContinuousLinearMap.opNorm_le_bound _ hM
    intro a
    rw [hSlope]
    rcases eq_or_ne r s with rfl | hrs
    · simpa only [slope_same, norm_zero] using mul_nonneg hM (norm_nonneg a)
    have hDeriv (t : ℝ) : ‖G t (U t a)‖ ≤ M * ‖a‖ := by
      calc
        ‖G t (U t a)‖ ≤ ‖G t‖ * ‖U t a‖ := (G t).le_opNorm (U t a)
        _ = ‖G t‖ * ‖a‖ := by rw [(U t).norm_map]
        _ ≤ M * ‖a‖ := mul_le_mul_of_nonneg_right (hb t) (norm_nonneg a)
    have hDiff : ‖U r a - U s a‖ ≤ (M * ‖a‖) * ‖r - s‖ :=
      Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun t _ => (hU t a).hasDerivWithinAt) (fun t _ => hDeriv t)
        convex_univ (Set.mem_univ s) (Set.mem_univ r)
    rw [slope_def_module, norm_smul, norm_inv, ← div_eq_inv_mul]
    exact (div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hrs))).mpr hDiff
  have hStrong (a : H.E) : Tendsto (fun r => Q r a) (𝓝[≠] s)
      (𝓝 ((G s * unitaryOp (U s)) a)) := by
    change Tendsto (fun r => Q r a) (𝓝[≠] s) (𝓝 (G s (U s a)))
    simpa only [hSlope] using hasDerivAt_iff_tendsto_slope.mp (hU s a)
  have hLiftSlope (r : ℝ) : J₀.left.pull (Q r) v = slope (fun t => V t v) s r := by
    dsimp only [Q]
    rw [map_smul, map_sub, ← hV r, ← hV s, smul_apply, sub_apply,
      Complex.coe_smul, slope_def_module]
    rfl
  have hLiftProd : J₀.left.pull (G s * unitaryOp (U s)) v = J₀.left.pull (G s) (V s v) := by
    have hMul : J₀.left.pull (G s * unitaryOp (U s)) =
        J₀.left.pull (G s) * J₀.left.pull (unitaryOp (U s)) :=
      map_mul (splitLeftHom J₀) (G s) (unitaryOp (U s))
    rw [hMul, mul_apply_eq_comp, ← hV]
    rfl
  apply hasDerivAt_iff_tendsto_slope.mpr
  simpa only [hLiftSlope, hLiftProd] using splitLeft_strong J₀ hBound hStrong v

end QG.Scalar.Measurements.Stations
