import QG.Scalar.Measurements.Survey.Estimation.PilotIdealKernel

/-! Parseval transfer from occupied level columns to the ideal residue law. -/

noncomputable section

open scoped Classical

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Boson QG.Canonical QG.Canonical.Stations
open private pilotFourier pilot_fourier_parseval
  from QG.Scalar.Measurements.Survey.Estimation.PilotCyclic

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x} {L : ℝ} {K : Hilbert}

/-- The installed Fourier readout acting on a carrier that may include spectators. -/
def pilotTransferColumns (a : Arm w L) (v : Fin a.P → K.E) (m : Fin a.P) : K.E :=
  pilotFourier (fun j => (a.weights j : ℂ) • v j) m

theorem pilot_transfer_columns_parseval (a : Arm w L) (v : Fin a.P → K.E) :
    ∑ m : Fin a.P, ‖pilotTransferColumns a v m‖ ^ 2 =
      ∑ j : Fin a.P, a.weights j ^ 2 * ‖v j‖ ^ 2 := by
  unfold pilotTransferColumns
  rw [pilot_fourier_parseval a.levels_positive]
  simp only [norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]

theorem pilot_transfer_columns_map {J : Hilbert} (a : Arm w L) (F : K.E →ₗ[ℂ] J.E)
    (v : Fin a.P → K.E) (m : Fin a.P) :
    pilotTransferColumns a (fun j => F (v j)) m = F (pilotTransferColumns a v m) := by
  simp only [pilotTransferColumns, pilotFourier, map_smul, map_sum]

private theorem pilot_transfer_columns_sub (a : Arm w L) (u v : Fin a.P → K.E) (m : Fin a.P) :
    pilotTransferColumns a u m - pilotTransferColumns a v m =
      pilotTransferColumns a (fun j => u j - v j) m := by
  simp only [pilotTransferColumns, pilotFourier, smul_sub, Finset.sum_sub_distrib]

private theorem pilot_normSquare_l1 {n : ℕ} (u v : Fin n → K.E) {q : ℝ} (hq : 0 ≤ q)
    (hu : (∑ m, ‖u m‖ ^ 2) = q) (hv : (∑ m, ‖v m‖ ^ 2) = q) :
    (∑ m, |‖u m‖ ^ 2 - ‖v m‖ ^ 2|) ≤
      (2 * Real.sqrt q) * Real.sqrt (∑ m, ‖u m - v m‖ ^ 2) := by
  let s (m : Fin n) := ‖u m‖ + ‖v m‖
  let d (m : Fin n) := ‖u m - v m‖
  have hs (m : Fin n) : 0 ≤ s m := add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hPoint (m : Fin n) : |‖u m‖ ^ 2 - ‖v m‖ ^ 2| ≤ s m * d m := by
    rw [sq_sub_sq, abs_mul, abs_of_nonneg (hs m)]
    exact mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le (u m) (v m)) (hs m)
  have hS : (∑ m, (s m)^2) ≤ 4*q := by
    calc
      _ ≤ ∑ m, 2 * (‖u m‖^2 + ‖v m‖^2) := by
        apply Finset.sum_le_sum
        intro m _
        dsimp only [s]
        nlinarith [sq_nonneg (‖u m‖ - ‖v m‖)]
      _ = _ := by rw [← Finset.mul_sum, Finset.sum_add_distrib, hu, hv]; ring
  have hCS := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    (f := fun m => (s m)^2) (g := fun m => (d m)^2) (r := fun m => s m * d m)
    (fun m _ => sq_nonneg _) (fun m _ => sq_nonneg _)
    (fun m _ => by rw [mul_pow])
  refine (Finset.sum_le_sum fun m _ => hPoint m).trans ?_
  apply (sq_le_sq₀ (Finset.sum_nonneg fun m _ => mul_nonneg (hs m) (norm_nonneg (u m - v m)))
    (by positivity)).mp
  have hD : 0 ≤ ∑ m, (d m)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  change (∑ m, s m * d m)^2 ≤ ((2 * Real.sqrt q) * Real.sqrt (∑ m, (d m)^2))^2
  rw [mul_pow, mul_pow, Real.sq_sqrt hq, Real.sq_sqrt hD]
  exact hCS.trans (mul_le_mul_of_nonneg_right (by simpa only [show (2 : ℝ)^2 = 4 by norm_num] using hS) hD)

/-- Compare unnormalized residue entries of the same parent mass. The
bound remains valid for mass zero and has no register-size multiplier. -/
theorem pilot_transfer_columns_l1 (a : Arm w L) (u v : Fin a.P → K.E) {q : ℝ}
    (hq : 0 ≤ q)
    (hu : (∑ j, a.weights j ^ 2 * ‖u j‖ ^ 2) = q)
    (hv : (∑ j, a.weights j ^ 2 * ‖v j‖ ^ 2) = q) :
    (∑ m : Fin a.P, |‖pilotTransferColumns a u m‖ ^ 2 - ‖pilotTransferColumns a v m‖ ^ 2|) ≤
      (2 * Real.sqrt q) * Real.sqrt (∑ j, a.weights j ^ 2 * ‖u j - v j‖ ^ 2) := by
  have h := pilot_normSquare_l1 (pilotTransferColumns a u) (pilotTransferColumns a v) hq
    ((pilot_transfer_columns_parseval a u).trans hu) ((pilot_transfer_columns_parseval a v).trans hv)
  simp_rw [pilot_transfer_columns_sub a u v] at h
  rwa [pilot_transfer_columns_parseval] at h

/-- A common endpoint isometry can include a fixed phase, a wait and an
isometric embedding into a carrier with spectators. The scalar supplies
the actual parent mass and works also when that mass is zero. -/
def pilotTransferIdeal (a : Arm w L) (V : Sectors x.H) (Φ : ℝ) (d : Amp)
    (J : Iso x.H K) (q : ℝ) (j : Fin a.P) : K.E :=
  (Real.sqrt q : ℂ) • J (pilotIdealArmColumn a V Φ d j)

theorem pilot_transfer_ideal_level_norm (a : Arm w L) (V : Sectors x.H) (Φ : ℝ) (d : Amp)
    (J : Iso x.H K) {q : ℝ} (hq : 0 ≤ q) (j : Fin a.P) :
    ‖pilotTransferIdeal a V Φ d J q j‖ ^ 2 = q := by
  rw [pilotTransferIdeal, norm_smul, J.norm_map, pilotIdealArmColumn, norm_smul,
    (V.displacement _).norm_map, V.vac_norm]
  simp [cis, Complex.norm_exp, Real.sq_sqrt hq]

theorem pilot_transfer_ideal_residue (a : Arm w L) (V : Sectors x.H) (Φ : ℝ) (d : Amp)
    (J : Iso x.H K) {q : ℝ} (hq : 0 ≤ q) (m : Fin a.P) :
    ‖pilotTransferColumns a (pilotTransferIdeal a V Φ d J q) m‖ ^ 2 =
      q * ‖pilotArmColumns a (pilotIdealArmColumn a V Φ d) m‖ ^ 2 := by
  let F : x.H.E →ₗ[ℂ] K.E := (Real.sqrt q : ℂ) • J.toLinearMap
  change ‖pilotTransferColumns a (fun j => F (pilotIdealArmColumn a V Φ d j)) m‖ ^ 2 = _
  rw [pilot_transfer_columns_map]
  change ‖(Real.sqrt q : ℂ) • J (pilotArmColumns a (pilotIdealArmColumn a V Φ d) m)‖ ^ 2 = _
  rw [norm_smul, J.norm_map, mul_pow, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hq]

end QG.Scalar.Measurements.Stations
