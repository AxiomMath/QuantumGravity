import QG.Scalar.Geometry.Radial.Evolution.RadialOuterSphere
import QG.Scalar.Geometry.MassVariation.MassRayStrongLiftGerm
import QG.Scalar.Geometry.Dirichlet.Plancherel

/-! A physical scalar energy floor gives a quantitative ADM floor on
the actual order-six stationary branch. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology BoundedContinuousFunction

namespace QG.Scalar.Geometry
open QG.ScalarModel QG.Geometry QG.Canonical QG.Canonical.BH.FractionSymbol Dirichlet
open QG.ScalarModel.BH (units)
open private radial_value_bounds from QG.Scalar.Geometry.Radial.Evolution.RadialOuterSphere

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 750000

/-- The integrated scalar configuration-gradient and momentum squares
in the physical coordinates of the radial solve. -/
def scalarSliceEnergy (y : Amp) : ℝ :=
  ∫ x, (∑ i, partialD (position y sc) i x ^ 2) + velocity y sc x ^ 2

/-- The Lichnerowicz source controls the unweighted physical scalar energy.
The constant is uniform for conformal factors bounded above by `M`. -/
theorem regularSolve_adm_lower_of_scalarSliceEnergy {q : Amp} {a : Aux} {ψ : ℝ → ℝ}
    (hs : regularSolve q a ψ) {M : ℝ} (hM : 1 ≤ M) (hupper : ∀ x : Space3, ψ ‖x‖ ≤ M) :
    scalarSliceEnergy (toEnergy units q) / (2 * M^7) ≤ mass ψ := by
  let y := toEnergy units q
  let u (x : Space3) := ψ ‖x‖
  let A (x : Space3) := (u x)^4 • spatialMomentum units y a x
  let f (x : Space3) := ∑ i, partialD (position y sc) i x ^ 2
  let p (x : Space3) := velocity y sc x ^ 2
  obtain ⟨hy, _, hEq, hreg, hint, he, _, _⟩ := hs
  have hM₀ : 0 < M := zero_lt_one.trans_le hM
  have hfreq (x : Space3) : 0 ≤ f x := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hmom (x : Space3) : 0 ≤ dot3 (A x) (A x) :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have hL (x : Space3) : -grad2 u x = Real.pi * f x * u x +
      (Real.pi * p x + 32 * Real.pi^2 * dot3 (A x) (A x)) * u x ^ (-7 : ℤ) := (hEq x).2.2.2.2
  have hsign (x : Space3) : grad2 u x ≤ 0 := by
    apply nonpos_of_neg_nonneg
    rw [hL]
    have hp := (hEq x).1
    exact add_nonneg (mul_nonneg (mul_nonneg Real.pi_pos.le (hfreq x)) hp.le)
      (mul_nonneg (add_nonneg (mul_nonneg Real.pi_pos.le (sq_nonneg _))
        (mul_nonneg (by positivity) (hmom x))) (zpow_nonneg hp.le _))
  have hgrad (i : Axis) : MemLp (partialD (position y sc) i) 2 volume :=
    (positionDerivative_l2_xNorm_two [i] (by simp) (by simp) hy sc).1
  have hvel : MemLp (velocity y sc) 2 volume :=
    (velocityDerivative_l2_xNorm_two [] (by simp) hy sc).1
  have hfi : Integrable f :=
    integrable_finsetSum _ fun i _ => (memLp_two_iff_integrable_sq (hgrad i).aestronglyMeasurable).mp (hgrad i)
  have hpi : Integrable p := (memLp_two_iff_integrable_sq hvel.aestronglyMeasurable).mp hvel
  have hcomparison : ∀ᵐ x : Space3 ∂volume,
      (Real.pi * (M ^ 7)⁻¹) * (f x + p x) ≤ -grad2 u x := by
    have hn : ∀ᵐ x : Space3 ∂volume, x ≠ 0 := compl_mem_ae_iff.2 (measure_singleton 0)
    filter_upwards [hn] with x hx
    have hu := (hEq x).1
    have hl : 1 ≤ u x := (radial_value_bounds (hreg 2) hint hsign he (norm_pos_iff.mpr hx)).1
    have hinv : (M^7)⁻¹ ≤ u x ^ (-7 : ℤ) := by
      rw [zpow_neg]
      change (M^7)⁻¹ ≤ (u x ^ (7 : ℕ))⁻¹
      exact (inv_le_inv₀ (pow_pos hM₀ 7) (pow_pos hu 7)).2
        (pow_le_pow_left₀ hu.le (hupper x) 7)
    have hone : (M^7)⁻¹ ≤ u x :=
      (inv_le_one_of_one_le₀ (one_le_pow₀ hM)).trans hl
    rw [hL, mul_add]
    apply add_le_add
    · rw [mul_right_comm]
      exact mul_le_mul_of_nonneg_left hone (mul_nonneg Real.pi_pos.le (hfreq x))
    · rw [mul_right_comm]
      exact (mul_le_mul_of_nonneg_left hinv (mul_nonneg Real.pi_pos.le (sq_nonneg _))).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (mul_nonneg (by positivity) (hmom x)))
          (zpow_nonneg hu.le _))
  have hInt := integral_mono_ae ((hfi.add hpi).const_mul (Real.pi * (M ^ 7)⁻¹)) hint.neg hcomparison
  change (∫ x, (Real.pi * (M ^ 7)⁻¹) * (f x + p x)) ≤ ∫ x, -grad2 u x at hInt
  rw [integral_const_mul, integral_neg] at hInt
  unfold scalarSliceEnergy mass
  change (∫ x, f x + p x) / (2*M^7) ≤ -(∫ x, grad2 u x) / (2*Real.pi)
  calc
    _ = ((Real.pi * (M ^ 7)⁻¹) * ∫ x, f x + p x) / (2 * Real.pi) := by
      field_simp [Real.pi_ne_zero, hM₀.ne']
    _ ≤ _ := div_le_div_of_nonneg_right hInt (by positivity)

/-- The actual order-six branch supplies one finite upper bound on every
admitted radial conformal factor using just its zeroth jet envelope. -/
theorem onBranch_radial_conformal_upper (B : ℕ → ℝ) : ∃ M ≥ (1 : ℝ),
    ∀ {y q : Amp} {a : Aux} {d : ℝ} {solve : Amp → Aux} {ψ : ℝ → ℝ},
      QG.Canonical.BH.onBranch y a 6 d B solve →
      xNorm 6 (toEnergy units q - y) < d → regularSolve q (solve (toEnergy units q)) ψ →
      ∀ x : Space3, ψ ‖x‖ ≤ M := by
  obtain ⟨R, hR, hrep⟩ := exists_auxiliary_of_stationary
  let L := (Fintype.card SmallBranch.AuxCoordinate : ℝ) * max (B 0) 0
  let U := scalarDerivativeBCF [] (by simp)
  let N := ‖U‖ * (R * L)
  have hU : 0 ≤ ‖U‖ := by positivity
  have hN : 0 ≤ N := by dsimp only [N, L]; positivity
  refine ⟨1 + N, by linarith, fun {y q a d solve ψ} hbranch hnear hs x => ?_⟩
  let v := toEnergy units q
  let b := solve v
  have hnorm : SmallBranch.auxNorm b ≤ L :=
    (onBranch_auxNorm_le_zeroth_bound hbranch hs.1 hnear).trans
      (mul_le_mul_of_nonneg_left (le_max_left _ _) (Nat.cast_nonneg _))
  obtain ⟨p, hEq, _, hp⟩ := hrep hs.2.1 (R := L + 1)
    ⟨onBranch_memLp_derivative hbranch hs.1 hnear, by linarith⟩
  change realizeAux p = b at hEq
  have hχ : ‖b.1.1 x‖ ≤ N := by
    rw [← hEq]
    change ‖U p.1.1 x‖ ≤ N
    refine ((U p.1.1).norm_coe_le_norm x).trans ((U.le_opNorm p.1.1).trans ?_)
    exact mul_le_mul_of_nonneg_left (((norm_fst_le p.1).trans (norm_fst_le p)).trans
      (hp.trans (mul_le_mul_of_nonneg_left hnorm hR.le))) hU
  have huv := hs.2.2.1 x
  have hb : ψ ‖x‖ ^ 4 ≤ 1 + N := by
    have h := (le_abs_self (b.1.1 x)).trans hχ
    rw [huv.2.1] at h
    linarith
  exact le_of_pow_le_pow_left₀ (by decide : (4 : ℕ) ≠ 0) (by linarith : 0 ≤ 1 + N)
    (hb.trans (le_self_pow₀ (by linarith : 1 ≤ 1+N) (by decide : 4 ≠ 0)))

/-- On the selected class, a common positive floor in the scalar
coordinate energy gives a common positive ADM margin. -/
theorem onBranch_radial_adm_margin (B : ℕ → ℝ) {m : ℝ} (hm : 0 < m) : ∃ lower > (0 : ℝ),
    ∀ {y q : Amp} {a : Aux} {d : ℝ} {solve : Amp → Aux} {ψ : ℝ → ℝ},
      QG.Canonical.BH.onBranch y a 6 d B solve →
      xNorm 6 (toEnergy units q - y) < d → regularSolve q (solve (toEnergy units q)) ψ →
      m ≤ scalarSliceEnergy (toEnergy units q) → lower ≤ mass ψ := by
  obtain ⟨M, hM, hupper⟩ := onBranch_radial_conformal_upper B
  refine ⟨m / (2 * M^7), div_pos hm (by positivity : 0 < 2*M^7), ?_⟩
  intro y q a d solve ψ hbranch hnear hs hf
  exact (div_le_div_of_nonneg_right hf (by positivity)).trans
    (regularSolve_adm_lower_of_scalarSliceEnergy hs hM (hupper hbranch hnear hs))


end QG.Scalar.Geometry
