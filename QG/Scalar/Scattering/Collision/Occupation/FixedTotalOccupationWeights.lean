import QG.Scalar.Scattering.Collision.Occupation.FixedTotalOccupationCommon

/-! Exponential weights on the physical screened occupation sum. A weighted
vector is represented by its scaled coordinates in the same Hilbert sum. -/

noncomputable section
open Filter Set
open scoped ENNReal Topology

namespace QG.Scalar.Scattering
open ScalarModel

private theorem lp_two_norm_sq {E : ℕ → Type*} [∀ n, NormedAddCommGroup (E n)]
    (u : lp E 2) : ‖u‖^2 = ∑' n, ‖u n‖^2 := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
    (lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) u)

private theorem summable_lp_two_sq {E : ℕ → Type*} [∀ n, NormedAddCommGroup (E n)]
    (u : lp E 2) : Summable (fun n => ‖u n‖^2) := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
    (lp.memℓp u).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)

private def occupationDiagonal {E : ℕ → Type*}
    [∀ n, NormedAddCommGroup (E n)] [∀ n, NormedSpace ℂ (E n)]
    (w : ℕ → ℂ) {C : ℝ} (hC : 0 ≤ C) (hw : ∀ n, ‖w n‖ ≤ C) :
    lp E 2 →L[ℂ] lp E 2 := by
  have hmem (u : lp E 2) : Memℓp (fun n => w n • u n) 2 := by
    apply memℓp_gen
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    refine ((summable_lp_two_sq u).mul_left (C^2)).of_nonneg_of_le (fun n => sq_nonneg _) ?_
    intro n
    rw [norm_smul, mul_pow]
    gcongr
    exact hw n
  let L : lp E 2 →ₗ[ℂ] lp E 2 :=
    { toFun := fun u => ⟨fun n => w n • u n, hmem u⟩
      map_add' := fun u v => by ext n; exact smul_add (w n) (u n) (v n)
      map_smul' := fun a u => by ext n; exact smul_comm (w n) a (u n) }
  refine L.mkContinuous C fun u => ?_
  apply le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (mul_nonneg hC (norm_nonneg u))
  rw [lp_two_norm_sq (L u), mul_pow, lp_two_norm_sq u, ← tsum_mul_left]
  apply (summable_lp_two_sq (L u)).tsum_le_tsum _ ((summable_lp_two_sq u).mul_left (C^2))
  intro n
  change ‖w n • u n‖^2 ≤ C^2 * ‖u n‖^2
  rw [norm_smul, mul_pow]
  gcongr
  exact hw n

private theorem occupationDiagonal_apply {E : ℕ → Type*}
    [∀ n, NormedAddCommGroup (E n)] [∀ n, NormedSpace ℂ (E n)]
    (w : ℕ → ℂ) {C : ℝ} (hC : 0 ≤ C) (hw : ∀ n, ‖w n‖ ≤ C) (u : lp E 2) (n : ℕ) :
    occupationDiagonal w hC hw u n = w n • u n := rfl

variable {P : Four} {hP : P ∈ futureCone}
local notation "Fibre" => FixedTotalOccupationSum P hP

/-- Scale each retained occupation by the outgoing exponential weight. -/
def fixedTotalWeightCut (β : ℝ) (hβ : 0 ≤ β) (N : ℕ) : Fibre →L[ℂ] Fibre :=
  occupationDiagonal (fun n => if n ≤ N then (Real.exp (β*n) : ℂ) else 0)
    (Real.exp_nonneg _) (C := Real.exp (β*N)) (fun n => by
      split_ifs with hn
      · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_monotone (mul_le_mul_of_nonneg_left (by exact_mod_cast hn) hβ)
      · rw [norm_zero]
        exact Real.exp_nonneg _)

theorem fixedTotalWeightCut_apply (β : ℝ) (hβ : 0 ≤ β) (N n : ℕ) (u : Fibre) :
    fixedTotalWeightCut β hβ N u n =
      if n ≤ N then (Real.exp (β*n) : ℂ) • u n else 0 := by
  rw [fixedTotalWeightCut, occupationDiagonal_apply]
  split_ifs <;> simp only [zero_smul]

theorem norm_fixedTotalWeightCut_apply_le (β : ℝ) (hβ : 0 ≤ β) (N : ℕ) (u : Fibre) :
    ‖fixedTotalWeightCut β hβ N u‖ ≤ Real.exp (β*N) * ‖u‖ := by
  have h := (fixedTotalWeightCut β hβ N).le_opNorm u
  have hnorm : ‖fixedTotalWeightCut (P := P) (hP := hP) β hβ N‖ ≤ Real.exp (β*N) := by
    unfold fixedTotalWeightCut occupationDiagonal
    exact LinearMap.mkContinuous_norm_le _ (Real.exp_nonneg _) _
  exact h.trans (mul_le_mul_of_nonneg_right hnorm (norm_nonneg u))

/-- Decode the exponential-weight representation into the physical Hilbert sum. -/
def fixedTotalWeightDecode (α : ℝ) (hα : 0 ≤ α) : Fibre →L[ℂ] Fibre :=
  occupationDiagonal (fun n => (Real.exp (-α*n) : ℂ)) zero_le_one
    (fun n => by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_zero]
      exact Real.exp_monotone (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα) (Nat.cast_nonneg n)))

theorem fixedTotalWeightDecode_apply (α : ℝ) (hα : 0 ≤ α) (u : Fibre) (n : ℕ) :
    fixedTotalWeightDecode α hα u n = (Real.exp (-α*n) : ℂ) • u n := rfl

/-- The common rest transport preserves each exponential occupation weight
on the exact screened fibres. -/
theorem fixedTotalWeightCut_sumUnitary (P : Four) (hP : P ∈ futureCone)
    (β : ℝ) (hβ : 0 ≤ β) (N : ℕ)
    (u : FixedTotalOccupationSum (1,0) unitOccupationTotal_future) :
    fixedTotalWeightCut β hβ N (fixedTotalOccupationSumUnitary P hP u) =
      fixedTotalOccupationSumUnitary P hP (fixedTotalWeightCut β hβ N u) := by
  ext n
  rw [fixedTotalWeightCut_apply, fixedTotalOccupationSumUnitary_apply,
    fixedTotalOccupationSumUnitary_apply, fixedTotalWeightCut_apply]
  split_ifs
  · exact ((fixedTotalOccupationUnitary n P hP).map_smul _ _).symm
  · exact (fixedTotalOccupationUnitary n P hP).map_zero.symm

theorem fixedTotalWeightDecode_sumUnitary (P : Four) (hP : P ∈ futureCone)
    (α : ℝ) (hα : 0 ≤ α) (u : FixedTotalOccupationSum (1,0) unitOccupationTotal_future) :
    fixedTotalWeightDecode α hα (fixedTotalOccupationSumUnitary P hP u) =
      fixedTotalOccupationSumUnitary P hP (fixedTotalWeightDecode α hα u) := by
  ext n
  rw [fixedTotalWeightDecode_apply, fixedTotalOccupationSumUnitary_apply,
    fixedTotalOccupationSumUnitary_apply, fixedTotalWeightDecode_apply]
  exact ((fixedTotalOccupationUnitary n P hP).map_smul _ _).symm

end QG.Scalar.Scattering
