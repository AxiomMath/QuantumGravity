import QG.Scalar.Fields.Transfers.MovingFittedHessian
import QG.Scalar.Integration.Calibration.CalibrationStaticFit
import QG.Scalar.Integration.Operations.DyadicSquareGates
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! On the positive plateau the differentiated square partition applies
only to residual native energies against the same reference energy. -/

noncomputable section

open Filter Set
open scoped Topology ContDiff

namespace QG.Scalar.Integration

open ScalarModel ScalarModel.BH QG.Canonical.BH
open private fitted_prefix fitted_second_gate from QG.Scalar.Fields.Transfers.MovingFittedHessian

variable {E : Type*} [NormedAddCommGroup E]

/-- On a positive plateau, the scheduled fit minus one stationary energy
has the same local prefix as the scheduled fit. Each term is now the
square gate times the normalized native residual. -/
theorem fittedCalibration_eventually_residual
    (s : Schedule) (b : Fits) (R : ℝ) (y : E → Amp) (A : E → ℝ) (p : E)
    (hHigh : 2 * r s.floor < R * e₀ (y p))
    (hE : ContinuousAt (fun z => R * e₀ (y z)) p) :
    ∃ N : ℕ, (∀ j ≥ N, s.χ j (R * e₀ (y p)) = 0) ∧
      (∑ j ∈ Finset.range N, s.χ j (R * e₀ (y p)) ^ 2) = 1 ∧
      (fun z => fitted s b R (y z) - A z) =ᶠ[𝓝 p]
        fun z => ∑ j ∈ Finset.range N, s.χ j (R * e₀ (y z)) ^ 2 *
          ((r j / R) * b.energy j (native R j (y z)) - A z) := by
  set M := R * e₀ (y p) + 1 with hM
  have hBase : R * e₀ (y p) < M := by rw [hM]; exact lt_add_one _
  obtain ⟨N, hN, hPrefix⟩ := fitted_prefix s b R M y p hBase hE
  have hZero {z : E} (hUpper : R * e₀ (y z) < M) (j : ℕ) (hj : N ≤ j) :
      s.χ j (R * e₀ (y z)) = 0 := by
    by_contra hn
    have hLow := ((s.support j).2.1 (subset_tsupport _ hn)).1
    linarith [hN j hj]
  have hPart {z : E} (hHighZ : 2 * r s.floor < R * e₀ (y z)) (hUpper : R * e₀ (y z) < M) :
      (∑ j ∈ Finset.range N, s.χ j (R * e₀ (y z)) ^ 2) = 1 := by
    have hr : 0 ≤ 2 * r s.floor := by unfold r; positivity
    have hUnit := s.inactive.2.2.2.2 (R * e₀ (y z)) (hr.trans hHighZ.le)
    rw [s.inactive.2.2.2.1 _ hHighZ.le, zero_pow (by decide : 2 ≠ 0), sub_zero] at hUnit
    rw [← hUnit.tsum_eq]
    symm
    apply tsum_eq_sum
    intro j hj
    have hj' : N ≤ j := by simpa only [Finset.mem_range, not_lt] using hj
    simp [hZero hUpper j hj']
  refine ⟨N, hZero hBase, hPart hHigh hBase, ?_⟩
  filter_upwards [hPrefix, hE.eventually (lt_mem_nhds hHigh),
    hE.eventually (gt_mem_nhds hBase)] with z hfit hHighZ hUpper
  rw [hfit]
  simp_rw [mul_sub, mul_assoc]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hPart hHighZ hUpper, one_mul]

variable [NormedSpace ℝ E]

/-- The first derivative needs residual tests only at nonzero gates. The
normalized row slopes enter with total weight one. The row value error
is multiplied by the sum of the absolute squared-gate derivatives. -/
theorem fittedCalibration_residual_first_le
    (s : Schedule) (b : Fits) (R : ℝ) (y : E → Amp) (A : E → ℝ) (p v : E)
    (hHigh : 2 * r s.floor < R * e₀ (y p))
    (hE : DifferentiableAt ℝ (fun z => R * e₀ (y z)) p)
    (hB : ∀ j, DifferentiableAt ℝ (fun z => b.energy j (native R j (y z))) p)
    (hA : DifferentiableAt ℝ A p) (e₀' e₁ : ℝ)
    (hRows : ∀ j, s.χ j (R * e₀ (y p)) ≠ 0 →
      let g := fun z => (r j / R) * b.energy j (native R j (y z)) - A z
      |g p| ≤ e₀' ∧ |fderiv ℝ g p v| ≤ e₁) :
    |fderiv ℝ (fun z => fitted s b R (y z) - A z) p v| ≤
      e₁ + (∑' j, |fderiv ℝ (fun z => s.χ j (R * e₀ (y z)) ^ 2) p v|) * e₀' := by
  obtain ⟨N, hZero, hMass, hPrefix⟩ :=
    fittedCalibration_eventually_residual s b R y A p hHigh hE.continuousAt
  let a (j : ℕ) (z : E) := s.χ j (R * e₀ (y z))
  let g (j : ℕ) (z : E) := (r j / R) * b.energy j (native R j (y z)) - A z
  let w (j : ℕ) (z : E) := a j z ^ 2
  have ha (j : ℕ) : DifferentiableAt ℝ (a j) p :=
    (((s.support j).1 1).differentiable (by decide) _).comp p hE
  have hw (j : ℕ) : DifferentiableAt ℝ (w j) p := (ha j).pow 2
  have hg (j : ℕ) : DifferentiableAt ℝ (g j) p :=
    ((differentiableAt_const (r j / R)).mul (hB j)).sub hA
  have hTerm (j : ℕ) : DifferentiableAt ℝ (fun z => w j z * g j z) p :=
    (hw j).mul (hg j)
  have hSquareZero (j : ℕ) (hz : a j p = 0) : fderiv ℝ (w j) p = 0 := by
    have hMin : IsLocalMin (w j) p := .of_forall fun z => by
      simpa [w, hz] using (sq_nonneg (a j z))
    exact hMin.fderiv_eq_zero
  let term (j : ℕ) := w j p * fderiv ℝ (g j) p v + fderiv ℝ (w j) p v * g j p
  have hEval : fderiv ℝ (fun z => fitted s b R (y z) - A z) p v =
      ∑ j ∈ Finset.range N, term j := by
    rw [hPrefix.fderiv_eq, fderiv_fun_sum (fun j _ => hTerm j), sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [term, fderiv_fun_mul (hw j) (hg j), add_apply, smul_apply, smul_eq_mul]
    ring
  have hTerm_le (j : ℕ) : |term j| ≤ w j p * e₁ + |fderiv ℝ (w j) p v| * e₀' := by
    by_cases hz : a j p = 0
    · simp [term, w, hz, show fderiv ℝ (fun z => a j z ^ 2) p = 0 from hSquareZero j hz]
    · obtain ⟨hValue, hSlope⟩ := hRows j hz
      have hW : 0 ≤ w j p := sq_nonneg _
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg hW]
      exact add_le_add (mul_le_mul_of_nonneg_left hSlope hW)
        (mul_le_mul_of_nonneg_left hValue (abs_nonneg _))
  have hGate : (∑' j, |fderiv ℝ (w j) p v|) =
      ∑ j ∈ Finset.range N, |fderiv ℝ (w j) p v| := by
    apply tsum_eq_sum
    intro j hj
    have hj' : N ≤ j := by simpa only [Finset.mem_range, not_lt] using hj
    simp [hSquareZero j (hZero j hj')]
  change _ ≤ e₁ + (∑' j, |fderiv ℝ (w j) p v|) * e₀'
  rw [hEval, hGate]
  refine (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_sum fun j _ => hTerm_le j).trans_eq ?_)
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
    show (∑ j ∈ Finset.range N, w j p) = 1 from hMass, one_mul]

/-- Both gate derivatives multiply native residuals of order at most two.
The stationary energy may have nonzero gradient and Hessian. -/
theorem fittedCalibration_residual_hessian
    (s : Schedule) (b : Fits) (R : ℝ) (y : E → Amp) (A : E → ℝ) (p : E)
    (hHigh : 2 * r s.floor < R * e₀ (y p))
    (hE : ContDiffAt ℝ 2 (fun z => R * e₀ (y z)) p)
    (hB : ∀ j, ContDiffAt ℝ 2 (fun z => b.energy j (native R j (y z))) p)
    (hA : ContDiffAt ℝ 2 A p) :
    let a (j : ℕ) (z : E) := s.χ j (R * e₀ (y z))
    let g (j : ℕ) (z : E) := (r j / R) * b.energy j (native R j (y z)) - A z
    ∃ N : ℕ, ∀ v w : E,
      iteratedFDeriv ℝ 2 (fun z => fitted s b R (y z) - A z) p ![v, w] =
        ∑ j ∈ (Finset.range N).filter (fun j => a j p ≠ 0),
          (a j p ^ 2 * iteratedFDeriv ℝ 2 (g j) p ![v, w] +
          2 * a j p * (fderiv ℝ (a j) p v * fderiv ℝ (g j) p w +
            fderiv ℝ (a j) p w * fderiv ℝ (g j) p v) +
          (2 * fderiv ℝ (a j) p v * fderiv ℝ (a j) p w +
            2 * a j p * iteratedFDeriv ℝ 2 (a j) p ![v, w]) * g j p) := by
  dsimp only
  obtain ⟨N, _, _, hPrefix⟩ := fittedCalibration_eventually_residual s b R y A p hHigh hE.continuousAt
  let a (j : ℕ) (z : E) := s.χ j (R * e₀ (y z))
  let g (j : ℕ) (z : E) := (r j / R) * b.energy j (native R j (y z)) - A z
  have ha (j : ℕ) : ContDiffAt ℝ 2 (a j) p :=
    ((s.support j).1 2).contDiffAt.comp p hE
  have hg (j : ℕ) : ContDiffAt ℝ 2 (g j) p := (contDiffAt_const.mul (hB j)).sub hA
  have hTerm (j : ℕ) : ContDiffAt ℝ 2 (fun z => a j z ^ 2 * g j z) p :=
    ((ha j).pow 2).mul (hg j)
  refine ⟨N, fun v w => ?_⟩
  rw [(hPrefix.iteratedFDeriv ℝ 2).eq_of_nhds,
    iteratedFDeriv_fun_sum_apply (fun j _ => hTerm j), sum_apply, Finset.sum_filter]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [fitted_second_gate (ha j) (hg j) v w]
  split_ifs with hj
  · rfl
  · have hZero : a j p = 0 := not_ne_iff.mp hj
    have hMin : IsLocalMin (a j) p := .of_forall fun z => hZero ▸ (s.support j).2.2 _
    simp [hZero, hMin.fderiv_eq_zero]

/-- The finite packet increment in the signed receiver comparison uses
the active native slope errors and the squared-gate variation on the
entire physical packet segment. -/
theorem fittedCalibration_packet_increment_le
    (s : Schedule) (b : Fits) {R : ℝ} (hR : 0 < R) (y : ℝ → Amp) (A : ℝ → ℝ)
    (e₀' e₁ L : ℝ) (hZero : 0 ≤ e₀')
    (hRows : ∀ t ∈ Icc 0 (R⁻¹ ^ 2),
      2 * r s.floor < R * e₀ (y t) ∧
      ContDiffAt ℝ 2 (fun z => R * e₀ (y z)) t ∧
      (∀ j, ContDiffAt ℝ 2 (fun z => b.energy j (native R j (y z))) t) ∧
      ContDiffAt ℝ 2 A t ∧
      (∀ j, s.χ j (R * e₀ (y t)) ≠ 0 →
        let g := fun z => (r j / R) * b.energy j (native R j (y z)) - A z
        |g t| ≤ e₀' ∧ |deriv g t| ≤ e₁) ∧
      (∑' j, |deriv (fun z => s.χ j (R * e₀ (y z)) ^ 2) t|) ≤ L) :
    |R ^ 2 * ((fitted s b R (y (R⁻¹ ^ 2)) - fitted s b R (y 0)) -
      (A (R⁻¹ ^ 2) - A 0))| ≤ e₁ + L * e₀' := by
  let F t := fitted s b R (y t)
  have hF (t : ℝ) (ht : t ∈ Icc 0 (R⁻¹ ^ 2)) : DifferentiableAt ℝ F t := by
    obtain ⟨_, hE, hB, _, _, _⟩ := hRows t ht
    exact (Fields.fittedSchedule_hessian s b R y t hE hB).1.differentiableAt (by decide)
  have hA (t : ℝ) (ht : t ∈ Icc 0 (R⁻¹ ^ 2)) : DifferentiableAt ℝ A t :=
    (hRows t ht).2.2.2.1.differentiableAt (by decide)
  apply calibration_relativePacket_le (F := F) hR
    (fun t ht => (hF t ht).differentiableWithinAt) (fun t ht => (hA t ht).differentiableWithinAt)
  intro t ht
  obtain ⟨hHigh, hE, hB, _, hRow, hGate⟩ := hRows t ht
  have hu : UniqueDiffWithinAt ℝ (Icc 0 (R⁻¹ ^ 2)) t :=
    uniqueDiffOn_Icc (pow_pos (inv_pos.mpr hR) 2) t ht
  rw [(hF t ht).hasDerivAt.hasDerivWithinAt.derivWithin hu,
    (hA t ht).hasDerivAt.hasDerivWithinAt.derivWithin hu,
    ← deriv_sub (hF t ht) (hA t ht)]
  have hBound := fittedCalibration_residual_first_le s b R y A t 1 hHigh
    (hE.differentiableAt (by decide)) (fun j => (hB j).differentiableAt (by decide))
    (hA t ht) e₀' e₁ (by simpa only [fderiv_apply_one_eq_deriv] using hRow)
  refine (by simpa only [fderiv_apply_one_eq_deriv] using hBound :
    |deriv (fun z => F z - A z) t| ≤
      e₁ + (∑' j, |deriv (fun z => s.χ j (R * e₀ (y z)) ^ 2) t|) * e₀').trans ?_
  exact add_le_add_right (mul_le_mul_of_nonneg_right hGate hZero) _

/-- On the common dyadicgate pack, any uniform relative bound on the
free energy slope controls the total first gate variation on the packet. -/
theorem fittedCalibration_packet_increment_of_dyadicGates_le
    (s : Schedule) (b : Fits) (hGate : s.χ = dyadicGate s.floor) :
    ∃ C ≥ (0 : ℝ), ∀ {R : ℝ} (_ : 0 < R) (y : ℝ → Amp) (A : ℝ → ℝ)
      (e₀' e₁ L : ℝ), 0 ≤ e₀' →
      (∀ t ∈ Icc 0 (R⁻¹ ^ 2),
        2 * r s.floor < R * e₀ (y t) ∧
        ContDiffAt ℝ 2 (fun z => R * e₀ (y z)) t ∧
        (∀ j, ContDiffAt ℝ 2 (fun z => b.energy j (native R j (y z))) t) ∧
        ContDiffAt ℝ 2 A t ∧
        (∀ j, s.χ j (R * e₀ (y t)) ≠ 0 →
          let g := fun z => (r j / R) * b.energy j (native R j (y z)) - A z
          |g t| ≤ e₀' ∧ |deriv g t| ≤ e₁) ∧
        |deriv (fun z => R * e₀ (y z)) t| ≤ L * (R * e₀ (y t))) →
      |R ^ 2 * ((fitted s b R (y (R⁻¹ ^ 2)) - fitted s b R (y 0)) -
        (A (R⁻¹ ^ 2) - A 0))| ≤ e₁ + C * L * e₀' := by
  obtain ⟨C, hC, hSum⟩ := dyadicGate_deriv_sq_sum_le
  refine ⟨C, hC, ?_⟩
  intro R hR y A e₀' e₁ L hε hRows
  apply fittedCalibration_packet_increment_le s b hR y A e₀' e₁ (C * L) hε
  intro t ht
  obtain ⟨hp, he, hb, ha, hrow, hs⟩ := hRows t ht
  refine ⟨hp, he, hb, ha, hrow, ?_⟩
  let u (z : ℝ) := R * e₀ (y z)
  have hu : 0 < u t := (show 0 ≤ 2 * r s.floor by unfold r; positivity).trans_lt hp
  have hd : DifferentiableAt ℝ u t := he.differentiableAt (by decide)
  have hEq (j : ℕ) : deriv (fun z => s.χ j (u z) ^ 2) t =
      deriv (fun z => dyadicGate s.floor j z ^ 2) (u t) * deriv u t := by
    rw [hGate]
    have hg : DifferentiableAt ℝ (fun z => dyadicGate s.floor j z ^ 2) (u t) :=
      ((((dyadicGate_support s.floor j).1 1).pow 2).differentiable (by decide) _)
    exact (hg.hasDerivAt.comp t hd.hasDerivAt).deriv
  change (∑' j, |deriv (fun z => s.χ j (u z) ^ 2) t|) ≤ C * L
  simp_rw [hEq, abs_mul]
  rw [tsum_mul_right]
  calc
    _ ≤ (C / u t) * |deriv u t| := mul_le_mul_of_nonneg_right (hSum s.floor _ hu) (abs_nonneg _)
    _ ≤ (C / u t) * (L * u t) := mul_le_mul_of_nonneg_left hs (div_nonneg hC hu.le)
    _ = C * L := by field_simp

end QG.Scalar.Integration
