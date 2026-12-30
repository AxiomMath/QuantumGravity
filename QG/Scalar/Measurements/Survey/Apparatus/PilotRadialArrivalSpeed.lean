import QG.Scalar.Measurements.Survey.Apparatus.PilotBondiFace
import QG.Scalar.Fields.Reconstruction.CausalStripRestriction
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! The signed radial speed of a future causal tangent in an isotropic ADM tube. -/

noncomputable section
open Set
open scoped ContDiff InnerProductSpace

namespace QG.Scalar.Laboratory.NativePilotAdmission
open QG.ScalarModel QG.Scalar.Fields

/-- The directional radial velocity lies between the two radial null
speeds. The radius is the original Euclidean radius in ADM coordinates. -/
theorem pilotRadialADM_causal_radialSpeed {ψ N V : ℝ} (hψ : 0 < ψ) (hN : 0 < N)
    {n : Space3} (hn : ‖n‖ = 1) {w : Four} (ht : 0 ≤ w.1)
    (hCausal : metricPair (pilotRadialADM ψ N V n) w w ≤ 0) :
    -(N / ψ^2 + V) * w.1 ≤ ⟪n,w.2⟫_ℝ ∧
      ⟪n,w.2⟫_ℝ ≤ (N / ψ^2 - V) * w.1 := by
  let u := w.2 + (w.1 * V) • n
  have hSym : (ψ ^ 4 • (1 : Mat3)).IsSymm := by
    ext i j
    simp [Matrix.one_apply, eq_comm]
  rw [pilotRadialADM, adm_metricPair _ _ _ hSym] at hCausal
  have hu : (fun j : Axis => w.2 j) + w.1 • (fun j => V * n j) = (fun j => u j) := by
    ext j
    simp [u, PiLp.add_apply, PiLp.smul_apply, mul_assoc]
  rw [hu, admSpatialPair, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul,
    smul_eq_mul, dotProduct, ← grazingInner_coords, real_inner_self_eq_norm_sq] at hCausal
  have hSpeed : ψ^2 * ‖u‖ ≤ N * w.1 := by
    apply (sq_le_sq₀ (by positivity) (mul_nonneg hN.le ht)).mp
    rw [mul_pow, mul_pow, ← pow_mul]
    norm_num only [Nat.reduceMul]
    nlinarith only [hCausal]
  have hNorm : ‖u‖ ≤ N / ψ^2 * w.1 := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hψ), mul_comm]
    exact hSpeed
  have hInner : |⟪n,u⟫_ℝ| ≤ N / ψ^2 * w.1 := by
    apply le_trans (abs_real_inner_le_norm _ _)
    simpa only [hn, one_mul] using hNorm
  rw [show ⟪n,u⟫_ℝ = ⟪n,w.2⟫_ℝ + w.1 * V by
    simp [u, inner_add_right, real_inner_smul_right, hn]] at hInner
  constructor <;> linarith only [(abs_le.mp hInner).1, (abs_le.mp hInner).2]

/-- Along an ADM curve away from the axis, the radius derivative is
the component of its spatial velocity in the outward unit direction. -/
theorem pilotRadialADM_hasDerivAt_radius {f : ℝ → Four} {w : Four} {s : ℝ}
    (hf : HasDerivAt f w s) (hAxis : (f s).2 ≠ 0) :
    HasDerivAt (fun u => ‖(f u).2‖) ⟪grazingUnitRadius (f s).2,w.2⟫_ℝ s := by
  have hSpace : HasDerivAt (fun u => (f u).2) w.2 s := hf.snd
  let h := hSpace.differentiableAt.norm ℝ hAxis
  have hD := h.hasDerivAt
  have hEq := (hD.pow 2).unique hSpace.norm_sq
  apply hD.congr_deriv
  rw [grazingUnitRadius, real_inner_smul_left, ← div_eq_inv_mul]
  apply (eq_div_iff (norm_ne_zero_iff.mpr hAxis)).2
  norm_num at hEq
  linarith only [hEq]

end QG.Scalar.Laboratory.NativePilotAdmission
