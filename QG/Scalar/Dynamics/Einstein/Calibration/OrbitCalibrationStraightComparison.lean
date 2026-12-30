import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationFlowBounds

/-! Comparing the signed calibration flow with a straight physical path. -/

noncomputable section

open Set

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields
open QG.Scalar.Geometry (x_add x_smul)
open QG.Scalar.Geometry.Dirichlet (amplitude_norm_of_order)

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 4096

namespace OrbitBank.Flow

/-- The backward unit-time endpoint stays within twice the initial discrepancy
plus twice the uniform velocity residual of the straight reference path. -/
theorem straight {S : OrbitBank} {c : Constants} {r' r : ℝ} {x : Amp} {y : ℝ → Amp}
    (h : Flow S c r' x y) (hr : Small c r) (hle : r' ≤ r) {a u : Amp}
    (ha : X 2 a) (hu : X 2 u) (hCap : ∀ t ∈ uIcc (0 : ℝ) (-1), xNorm 2 (a + t • u) ≤ r)
    {ε : ℝ} (hε : 0 ≤ ε) (herr : ∀ t ∈ uIcc (0 : ℝ) (-1), ∀ hv : Amplitude (a + t • u),
      normAmp (S.field c (orbitPoint hv) - u) ≤ ε) :
    normAmp (y (-1) - (a - u)) ≤ 2 * (normAmp (x - a) + ε) := by
  let ha₀ := (amplitude_norm_of_order ha).1
  let hu₀ := (amplitude_norm_of_order hu).1
  let U := orbitPoint hu₀
  let line (t : ℝ) := orbitPoint ha₀ + t • U
  let d (t : ℝ) := orbitPoint (h.valid t) - line t
  let K := (field_lipschitz c).choose * r
  have hK : 0 ≤ K := mul_nonneg (field_lipschitz c).choose_spec.1 hr.pos.le
  have hOrder (t : ℝ) : X 2 (a + t • u) := x_add ha (x_smul t hu)
  have hv (t : ℝ) : Amplitude (a + t • u) :=
    amplitude_add ha₀ (Fields.line_valid hu₀ t)
  have hLine (t : ℝ) : orbitPoint (hv t) = line t := by
    change _ = orbitPoint ha₀ + t • U
    rw [orbit_point_add ha₀ (Fields.line_valid hu₀ t),
      orbit_point_smul t hu₀ (Fields.line_valid hu₀ t)]
  have hNorm (t : ℝ) : ‖d t‖ = normAmp (y t - (a + t • u)) := by
    change ‖orbitPoint (h.valid t) - line t‖ = _
    rw [← hLine, ← orbit_point_sub, orbit_point_norm]
  have hc : Continuous (fun t => ‖d t‖) :=
    (h.continuous.sub (continuous_const.add (continuous_id.smul continuous_const))).norm
  obtain ⟨s, hs, hMax⟩ := isCompact_uIcc.exists_isMaxOn
    (⟨0, left_mem_uIcc⟩ : (uIcc (0 : ℝ) (-1)).Nonempty) hc.continuousOn
  have hSeg : uIcc 0 s ⊆ uIcc 0 (-1 : ℝ) := uIcc_subset_uIcc left_mem_uIcc hs
  let vel (t : ℝ) := S.speed c (orbitPoint (h.valid t)) - U
  have hDeriv (t : ℝ) (ht : t ∈ uIcc 0 s) : HasDerivWithinAt d (vel t) (uIcc 0 s) t := by
    have hd : HasDerivAt line U t := by
      simpa only [line, one_smul] using
        (((hasDerivAt_id' t).smul_const U).const_add (orbitPoint ha₀))
    exact ((h.equation t (inner_time (hSeg ht))).fun_sub hd).hasDerivWithinAt
  have hVel (t : ℝ) (ht : t ∈ uIcc 0 s) : ‖vel t‖ ≤ K * ‖d s‖ + ε := by
    let Y := orbitPoint (h.valid t)
    have hY := S.field_valid c (h.valid t) (h.order t 2).1
    have hL := S.field_valid c (hv t) (hOrder t)
    have hLip : ‖S.speed c Y - S.speed c (line t)‖ ≤ K * ‖d t‖ := by
      rw [← hLine, S.speed_point c Y hY, S.speed_point c _ hL,
        ← orbit_point_sub, orbit_point_norm, hNorm]
      exact (field_lipschitz c).choose_spec.2 S (h.valid t) (hv t) (h.order t 2).1
        (hOrder t) ((h.cap t).trans hle) (hCap t (hSeg ht))
    have hRes : ‖S.speed c (line t) - U‖ ≤ ε := by
      change ‖S.speed c (line t) - orbitPoint hu₀‖ ≤ ε
      rw [← hLine, S.speed_point c _ hL, ← orbit_point_sub, orbit_point_norm]
      exact herr t (hSeg ht) (hv t)
    have hSplit : vel t = (S.speed c Y - S.speed c (line t)) + (S.speed c (line t) - U) := by
      dsimp only [vel, Y]
      abel
    rw [hSplit]
    exact (norm_add_le _ _).trans
      (add_le_add (hLip.trans (mul_le_mul_of_nonneg_left (hMax (hSeg ht)) hK)) hRes)
  have hInc := (convex_uIcc (𝕜 := ℝ) 0 s).norm_image_sub_le_of_norm_hasDerivWithin_le
    hDeriv hVel left_mem_uIcc right_mem_uIcc
  have hInc' : ‖d s - d 0‖ ≤ K * ‖d s‖ + ε := by
    rw [sub_zero, Real.norm_eq_abs] at hInc
    exact hInc.trans (mul_le_of_le_one_right
      (add_nonneg (mul_nonneg hK (norm_nonneg _)) hε) (bounded_time hs))
  have hInitial : ‖d 0‖ = normAmp (x - a) := by
    rw [hNorm, h.initial, zero_smul, add_zero]
  have hDist : ‖d s‖ ≤ (K * ‖d s‖ + ε) + normAmp (x - a) := by
    rw [← hInitial]
    calc
      ‖d s‖ = ‖(d s - d 0) + d 0‖ := by rw [sub_add_cancel]
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add hInc' le_rfl)
  have hHalf : K * ‖d s‖ ≤ (1 / 2) * ‖d s‖ :=
    mul_le_mul_of_nonneg_right (by unfold K; linarith only [hr.contraction]) (norm_nonneg _)
  have hEnd : ‖d (-1)‖ = normAmp (y (-1) - (a - u)) := by
    rw [hNorm, neg_smul, one_smul, sub_eq_add_neg a u]
  rw [← hEnd]
  exact (hMax right_mem_uIcc).trans (by linarith only [hDist, hHalf])

end OrbitBank.Flow

end QG.Scalar.Dynamics.Einstein
