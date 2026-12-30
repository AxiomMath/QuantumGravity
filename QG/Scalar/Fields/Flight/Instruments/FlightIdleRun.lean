import QG.Scalar.Measurements.Stations.Writing.StationCopyDeriv
import QG.Scalar.Measurements.Stations.Pulses.StationPredictionReaderIdle

/-! Lifting strong evolution on a closed interval while keeping the spectator idle. -/

noncomputable section

open Filter Set QG.ScalarModel QG.Recognition QG.Witness
open QG.Scalar.Measurements.Stations
open scoped Topology

namespace QG.Scalar.Fields

open private splitLeftHom splitLeft_strong from QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateMarkedWeylDensity

set_option autoImplicit false

/-- The lifted evolution preserves the initial value and closed-interval
continuity. Its derivative on the interior uses the generator on the
evolving leg. -/
theorem flight_idle_run {H K Y : Hilbert} (J₀ : Split H K Y)
    (U : ℝ → Unitary H H) (G : ℝ → Op H) {a b M : ℝ}
    (hM : 0 ≤ M) (hb : ∀ t ∈ Ioo a b, ‖G t‖ ≤ M)
    (hu : ∀ v, U a v = v) (hc : ∀ v, ContinuousOn (fun s => U s v) (Icc a b))
    (hU : ∀ s ∈ Ioo a b, ∀ v, HasDerivAt (fun r => U r v) (G s (U s v)) s) :
    let V := fun s => stationPrefixIdleLift J₀ (U s)
    (∀ v, V a v = v) ∧ (∀ v, ContinuousOn (fun s => V s v) (Icc a b)) ∧
      ∀ s ∈ Ioo a b, ∀ v, HasDerivAt (fun r => V r v) (J₀.left.pull (G s) (V s v)) s := by
  intro V
  have hV (s : ℝ) : unitaryOp (V s) = J₀.left.pull (unitaryOp (U s)) :=
    stationPrefixIdleLift_op J₀ (U s)
  refine ⟨?_, ?_, ?_⟩
  · intro v
    have hUa : unitaryOp (U a) = (1 : Op H) := ContinuousLinearMap.ext hu
    change unitaryOp (V a) v = v
    rw [hV, hUa, J₀.left.total]
    rfl
  · intro v s hs
    change Tendsto (fun r => unitaryOp (V r) v) (𝓝[Icc a b] s) (𝓝 (unitaryOp (V s) v))
    have hBound (r : ℝ) : ‖unitaryOp (U r)‖ ≤ 1 := by
      apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      intro x
      change ‖U r x‖ ≤ 1 * ‖x‖
      rw [(U r).norm_map, one_mul]
    simpa only [hV] using splitLeft_strong (T := unitaryOp (U s)) (l := 𝓝[Icc a b] s)
      J₀ hBound (fun x => hc x s hs) v
  · intro s hs v
    let q (r : ℝ) : Op H := (↑((r - s)⁻¹) : ℂ) • (unitaryOp (U r) - unitaryOp (U s))
    let Q (r : ℝ) : Op H := if r ∈ Ioo a b then q r else 0
    have hSlope (r : ℝ) (x : H.E) : q r x = slope (fun t => U t x) s r := by
      simp only [q, smul_apply, sub_apply, Complex.coe_smul, slope_def_module]
      rfl
    have hBound (r : ℝ) : ‖Q r‖ ≤ M := by
      by_cases hr : r ∈ Ioo a b
      · rw [show Q r = q r from ite_eq_left hr]
        apply ContinuousLinearMap.opNorm_le_bound _ hM
        intro x
        rw [hSlope]
        rcases eq_or_ne r s with rfl | hrs
        · simpa only [slope_same, norm_zero] using mul_nonneg hM (norm_nonneg x)
        have hDeriv (t : ℝ) (ht : t ∈ Ioo a b) : ‖G t (U t x)‖ ≤ M * ‖x‖ := by
          calc
            _ ≤ ‖G t‖ * ‖U t x‖ := (G t).le_opNorm (U t x)
            _ = ‖G t‖ * ‖x‖ := by rw [(U t).norm_map]
            _ ≤ M * ‖x‖ := mul_le_mul_of_nonneg_right (hb t ht) (norm_nonneg x)
        have hDiff : ‖U r x - U s x‖ ≤ (M * ‖x‖) * ‖r - s‖ :=
          Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
            (fun t ht => (hU t ht x).hasDerivWithinAt) hDeriv (convex_Ioo a b) hs hr
        rw [slope_def_module, norm_smul, norm_inv, ← div_eq_inv_mul]
        exact (div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hrs))).mpr hDiff
      · rw [show Q r = 0 from ite_eq_right hr, norm_zero]
        exact hM
    have hNear : ∀ᶠ r in 𝓝[≠] s, r ∈ Ioo a b :=
      (isOpen_Ioo.eventually_mem hs).filter_mono nhdsWithin_le_nhds
    have hStrong (x : H.E) : Tendsto (fun r => Q r x) (𝓝[≠] s)
        (𝓝 ((G s * unitaryOp (U s)) x)) := by
      change Tendsto (fun r => Q r x) (𝓝[≠] s) (𝓝 (G s (U s x)))
      refine (hasDerivAt_iff_tendsto_slope.mp (hU s hs x)).congr' ?_
      filter_upwards [hNear] with r hr
      rw [show Q r = q r from ite_eq_left hr, hSlope]
    have hLiftSlope (r : ℝ) (hr : r ∈ Ioo a b) :
        J₀.left.pull (Q r) v = slope (fun t => V t v) s r := by
      rw [show Q r = q r from ite_eq_left hr]
      dsimp only [q]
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
    rw [← hLiftProd]
    exact (splitLeft_strong J₀ hBound hStrong v).congr' (hNear.mono hLiftSlope)

end QG.Scalar.Fields
