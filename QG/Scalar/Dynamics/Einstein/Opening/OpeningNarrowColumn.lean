import QG.Scalar.Fields.Transfers.MovingDyadicGate
import QG.Scalar.Fields.Returns.Closing.RareReturnClosingPairDisplacement
import QG.Scalar.Integration.Splitting.RegisteredConversionFloor
import QG.Scalar.Dynamics.Radiation.JointGraphs.ClosingListBroadJetAlgebra
import QG.Scalar.Dynamics.Radiation.Profiles.LargeBroadProfileError
import QG.Scalar.Dynamics.Einstein.MovingFrames.ComovingBand

/-! Joint-column approximation for the squared narrow opening window. -/

noncomputable section

open Filter
open scoped ContDiff Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel ScalarModel.BH Boson Recognition Fields QG.Spectral Radiation
open QG.Scalar.Integration.RegisteredConversionWindow (narrow)
open private closing_pair_subpower_mul from QG.Scalar.Fields.Returns.Closing.RareReturnClosingPairDisplacement

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000

/-- The squared narrow window on the physical energy spectrum admits joint
column approximants of arbitrary power accuracy in the opening scale. -/
theorem opening_narrow_column (c : Constants) (s : Schedule)
    (hSchedule : ∀ j ≥ s.floor, s.χ j = fun t => normalizedScheduleGate (t / r j))
    {j : ℕ → ℕ} (hj : Tendsto j atTop atTop) {L : ℕ → ℝ}
    (hL : Tendsto L atTop atTop) (hRatio : subpower atTop L (fun n => L n / (c.mass * r (j n))) 0)
    (U : ℕ → Unitary completedHilbert completedHilbert) (a : ℕ → ℝ)
    (K : ℕ → Module.End ℂ (movingEnergyCore (completedSectors.jointEnergy c.hbar 1)))
    (hK : BroadControlled (completedSectors.jointEnergy c.hbar 1) L K)
    (hG : ∀ᶠ n in atTop, ∀ i : ℕ, ∀ v : movingEnergyCore (completedSectors.jointEnergy c.hbar 1),
      Graph ((completedSectors.fock c.hbar).energy.mult ((fun t : ℝ => ((t - a n : ℝ) : ℂ))^i))
        (U n v.1) (U n (((K n)^i) v).1))
    (v : ℕ → movingEnergyCore (completedSectors.jointEnergy c.hbar 1))
    (hv : JointColumn (completedSectors.jointEnergy c.hbar 1) L (fun n => (v n).1)) :
    let E := (completedSectors.fock c.hbar).energy
    let M n := E.bounded (fun e => narrow c s (j n) e * narrow c s (j n) e)
    BroadApproxColumn (completedSectors.jointEnergy c.hbar 1) L
      (fun n => (U n).symm (M n (U n (v n).1))) := by
  intro E M
  let Jc := completedSectors.jointEnergy c.hbar 1
  let q (n : ℕ) (t : ℝ) := (L n)⁻¹ * t
  have hq (n : ℕ) : Measurable (q n) := measurable_const.mul measurable_id
  let A (n : ℕ) := (marginal E (hq n)).spectral
  let a₀ (n : ℕ) := q n (a n)
  let K₀ (n : ℕ) := (L n : ℂ)⁻¹ • K n
  have hK₀ : BroadControlled Jc L K₀ := by
    simpa only [K₀, pow_one] using hK.inv_scale hL 1
  have hScaled : BroadControlled Jc L (fun n => (L n : ℂ) • K₀ n) := by
    apply hK.congr
    filter_upwards [hL.eventually_gt_atTop (0 : ℝ)] with n hn
    dsimp only [K₀]
    rw [smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hn.ne'), one_smul]
  have hGraph : ∀ᶠ n in atTop, ∀ (i : ℕ) (w : movingEnergyCore Jc),
      Graph ((A n).mult ((fun t : ℝ => ((t - a₀ n : ℝ) : ℂ))^i))
        (U n w.1) (U n (((K₀ n)^i) w).1) := by
    filter_upwards [hG] with n hGn i w
    let f : ℝ → ℂ := (fun t : ℝ => ((t - a n : ℝ) : ℂ)) ^ i
    let g : ℝ → ℂ := (fun t : ℝ => ((t - a₀ n : ℝ) : ℂ)) ^ i
    have hf : Measurable f := by dsimp only [f]; fun_prop
    have hg : Measurable g := by dsimp only [g]; fun_prop
    have hComposition : g ∘ q n = ((L n : ℂ)⁻¹)^i • f := by
      funext t
      change (((L n)⁻¹*t - (L n)⁻¹*a n : ℝ) : ℂ)^i =
        ((L n : ℂ)⁻¹)^i * (((t - a n : ℝ) : ℂ)^i)
      rw [← mul_pow, ← Complex.ofReal_inv, ← Complex.ofReal_mul, mul_sub]
    change Graph ((A n).mult g) (U n w.1) (U n (((K₀ n)^i) w).1)
    apply (marginalGraph E (hq n) hg _ _).2
    rw [hComposition]
    simpa only [K₀, smul_pow, LinearMap.smul_apply, Submodule.coe_smul_of_tower, map_smul] using
      graphSmul hf (hGn i w) (((L n : ℂ)⁻¹)^i)
  let β (n : ℕ) := L n / (c.mass * r (j n))
  let γ : ℝ → ℝ := normalizedScheduleGate * normalizedScheduleGate
  let χ (n : ℕ) (t : ℝ) := γ (β n * t)
  have hγ : ContDiff ℝ ∞ γ := normalizedScheduleGate_smooth.mul normalizedScheduleGate_smooth
  have hχ (n : ℕ) : ContDiff ℝ ∞ (χ n) ∧ ∀ t, |χ n t| ≤ 1 := by
    refine ⟨hγ.comp (contDiff_const.mul contDiff_id), fun t => ?_⟩
    have hGate : |normalizedScheduleGate (β n*t)| ≤ 1 := by
      rw [normalizedScheduleGate, abs_mul]
      exact (mul_le_mul (Real.abs_sin_le_one _) (Real.abs_cos_le_one _) (abs_nonneg _)
        zero_le_one).trans_eq (one_mul _)
    change |normalizedScheduleGate (β n*t) * normalizedScheduleGate (β n*t)| ≤ 1
    rw [abs_mul]
    exact (mul_le_mul hGate hGate (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hBorel (n : ℕ) : IsBoundedBorel (fun t => (χ n t : ℂ)) :=
    ⟨(hχ n).1.continuous.measurable.complex_ofReal, 1, fun t => by
      simpa only [Complex.norm_real, Real.norm_eq_abs] using (hχ n).2 t⟩
  have hPow (i : ℕ) : subpower atTop L (fun n => (β n)^i) 0 := by
    induction i with
    | zero => simpa only [pow_zero] using response_constant_cost hL 1
    | succ i hi => simpa only [pow_succ] using closing_pair_subpower_mul hL hi hRatio
  have derivative_price (i : ℕ) : ∃ B : ℕ → ℝ, subpower atTop L B 0 ∧
      ∀ n t, ‖iteratedDeriv i (χ n) t‖ ≤ B n := by
    have hCompact : HasCompactSupport γ := normalizedScheduleGate_compact.mul_right
    obtain ⟨C, hC, hBound⟩ := hCompact.exists_bound_iteratedFDeriv hγ i
    refine ⟨fun n => C * |β n|^i, ?_, fun n t => ?_⟩
    · intro ε hε
      filter_upwards [closing_pair_subpower_mul hL (response_constant_cost hL C) (hPow i) ε hε]
        with n hn
      change |C * (β n)^i| ≤ L n ^ (0 + ε) at hn
      simpa only [abs_mul, abs_pow, abs_of_nonneg (pow_nonneg (abs_nonneg (β n)) i)] using hn
    · change ‖iteratedDeriv i (fun x => γ (β n * x)) t‖ ≤ C * |β n|^i
      rw [iteratedDeriv_comp_const_mul (hγ.of_le (by exact_mod_cast le_top)),
        norm_mul, norm_pow, Real.norm_eq_abs, mul_comm C]
      exact mul_le_mul_of_nonneg_left (by
        simpa only [norm_iteratedFDeriv_eq_norm_iteratedDeriv] using hBound i le_rfl (β n*t))
        (pow_nonneg (abs_nonneg _) _)
  have hWindow : ∀ᶠ n in atTop, (A n).bounded (fun t => (χ n t : ℂ)) = M n := by
    filter_upwards [hj.eventually_ge_atTop s.floor, hL.eventually_gt_atTop (0 : ℝ)]
      with n hFloor hn
    change (marginal E (hq n)).spectral.bounded (fun t => (χ n t : ℂ)) = M n
    rw [marginalBounded E (hq n) (hBorel n)]
    congr 1
    funext t
    have hCoordinate : β n * q n t = (t / c.mass) / r (j n) := by
      simp only [β, q, div_eq_mul_inv, mul_inv_rev]
      calc
        _ = (L n * (L n)⁻¹) * (t * c.mass⁻¹ * (r (j n))⁻¹) := by ring
        _ = _ := by rw [mul_inv_cancel₀ hn.ne', one_mul]
    change ((γ (β n * q n t) : ℝ) : ℂ) = narrow c s (j n) t * narrow c s (j n) t
    rw [hCoordinate, narrow, hSchedule _ hFloor, ← Complex.ofReal_mul]
    rfl
  intro p hp
  let k := ⌈p⌉₊
  let P (n : ℕ) := newtonProfilePolynomial (χ n) (a₀ n) k (K₀ n)
  have hP : BroadControlled Jc L P := by
    unfold P newtonProfilePolynomial
    apply BroadControlled.sum (Finset.range (k+1))
    intro i _
    apply (hK₀.pow i).smul hL
    obtain ⟨B, hB, hDeriv⟩ := derivative_price i
    intro ε hε
    filter_upwards [hB ε hε] with n hn
    rw [abs_of_nonneg (norm_nonneg _), Complex.norm_real, norm_div,
      Real.norm_of_nonneg (by positivity : 0 ≤ (i.factorial : ℝ))]
    exact ((div_le_self (norm_nonneg _) (by exact_mod_cast Nat.factorial_pos i)).trans
      (hDeriv n (a₀ n))).trans ((le_abs_self _).trans hn)
  obtain ⟨B, hB, hDeriv⟩ := derivative_price (k+1)
  have hError := broad_profile_error hL A U (Eventually.of_forall hχ) a₀ k hB
    (Eventually.of_forall hDeriv) hScaled hGraph hv
  refine ⟨fun n => (P n (v n)).1, hP v hv, ?_⟩
  filter_upwards [hError, hWindow, hL.eventually_ge_atTop (1 : ℝ)] with n he hW hn
  rw [← (U n).norm_map (_ - _), map_sub, LinearIsometryEquiv.apply_symm_apply, ← hW]
  exact he.trans (Real.rpow_le_rpow_of_exponent_le hn (neg_le_neg (Nat.le_ceil p)))

end QG.Scalar.Dynamics.Einstein
