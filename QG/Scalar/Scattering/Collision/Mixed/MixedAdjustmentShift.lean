import QG.Scalar.Scattering.Collision.Mixed.MixedAdjustmentPhysicalLogProfile
import QG.Scalar.Scattering.Collision.Mixed.MixedAdjustmentTaylorPath

/-! Moving the trial while shifting every active log submass. On the
shifted path the Taylor coefficients sample one fixed submass, even
in the presence of spectators. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace QG.Scalar.Scattering

/-- Put the physical weight back on a log profile. -/
def mixedLogLift (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  if 0 < t then Real.exp ((3/2 : ℝ) * Real.log t) * f (Real.log t) else 0

theorem mixedLogLift_exp (f : ℝ → ℝ) (x : ℝ) :
    mixedLogLift f (Real.exp x) = Real.exp ((3/2 : ℝ)*x) * f x := by
  simp only [mixedLogLift, Real.exp_pos, ite_true, Real.log_exp]

theorem mixedLogLift_continuousOn {f : ℝ → ℝ} (hf : Continuous f) :
    ContinuousOn (mixedLogLift f) (Ioi 0) := by
  have h : ContinuousOn Real.log (Ioi 0) := Real.continuousOn_log.mono
    (fun t ht => ne_of_gt (show 0 < t from ht))
  exact (((continuousOn_const (c := (3/2 : ℝ))).mul h).rexp.mul (hf.comp_continuousOn h)).congr
    (fun t ht => ite_eq_left ht)

theorem mixedLogLift_measurable {f : ℝ → ℝ} (hf : Continuous f) : Measurable (mixedLogLift f) := by
  unfold mixedLogLift
  exact Measurable.ite measurableSet_Ioi
    ((measurable_const.mul Real.measurable_log).exp.mul (hf.measurable.comp Real.measurable_log))
    measurable_const

theorem mixedLogLift_eq {T : ℝ} (r : MixedAdjustmentTrial T) :
    mixedLogLift (mixedAdjustmentLogProfile r) = mixedAdjustmentProfile r := by
  funext t
  by_cases ht : 0 < t
  · conv => lhs; rw [← Real.exp_log ht, mixedLogLift_exp]
    exact (congrFun (mixedAdjustmentProfile_comp_exp_eq r) (Real.log t)).symm.trans
      (congrArg _ (Real.exp_log ht))
  · simp [mixedLogLift, mixedAdjustmentProfile, ht]

variable {T : ℝ} {r : MixedAdjustmentTrial T}

/-- All of the coefficients vanish on the open exterior of the
prescribed support. -/
theorem mixedAdjustmentLogProfile_exterior (r : MixedAdjustmentTrial T) (i : ℕ)
    {y : ℝ} (hy : T < Real.exp y) : iteratedDeriv i (mixedAdjustmentLogProfile r) y = 0 := by
  have he : mixedAdjustmentLogProfile r =ᶠ[𝓝 y] (fun _ => (0 : ℝ)) :=
    (Real.continuous_exp.continuousAt.eventually (Ioi_mem_nhds hy)).mono fun z hz =>
      r.property.2 _ hz.le
  rw [he.iteratedDeriv_eq i]
  simp

theorem MixedLogRegular.contDiff_jet (hr : MixedLogRegular r) (i : ℕ) :
    ContDiff ℝ ∞ (iteratedDeriv i (mixedAdjustmentLogProfile r)) := by
  induction i with
  | zero => simpa only [iteratedDeriv_zero] using hr.1
  | succ i ih =>
    rw [iteratedDeriv_succ]
    exact (contDiff_infty_iff_deriv.mp ih).2

theorem MixedLogRegular.estimate_jet (hr : MixedLogRegular r) (i k : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ l ≤ k, ∀ y,
      ‖iteratedDeriv l (iteratedDeriv i (mixedAdjustmentLogProfile r)) y‖ ≤ C := by
  obtain ⟨C,hC,h⟩ := hr.bounds (k+i)
  refine ⟨C,hC,fun l hl y => ?_⟩
  rw [iteratedDeriv_eq_iterate,iteratedDeriv_eq_iterate,← Function.iterate_add_apply,
    ← iteratedDeriv_eq_iterate]
  exact h _ (Nat.add_le_add_right hl i) y

/-- The fixed directions used by every finite Wick compression. -/
def mixedAdjustmentDirection (r : MixedAdjustmentTrial T) (i : ℕ) : ℝ → ℝ :=
  mixedLogLift (iteratedDeriv i (mixedAdjustmentLogProfile r))

/-- A log shift of the whole input trial, with the degree j-1
Taylor polynomial taken at the original submass. -/
def mixedAdjustmentShift (r : MixedAdjustmentTrial T) (j : ℕ) (h : ℝ) : ℝ → ℝ :=
  mixedLogLift (fun y => mixedAdjustmentTaylorLog r j h (y-h))

def mixedAdjustmentShiftCoeff (i : ℕ) (h : ℝ) : ℝ :=
  Real.exp ((5/2 : ℝ)*h) * (h^i / (i.factorial : ℝ))

theorem mixedAdjustmentShift_exp (r : MixedAdjustmentTrial T) (j : ℕ) (h y : ℝ) :
    Real.exp (y+h) * mixedAdjustmentShift r j h (Real.exp (y+h)) =
      ∑ i ∈ Finset.range j, mixedAdjustmentShiftCoeff i h *
        (Real.exp y * mixedAdjustmentDirection r i (Real.exp y)) := by
  simp only [mixedAdjustmentShift, mixedAdjustmentDirection, mixedLogLift_exp,
    add_sub_cancel_right, mixedAdjustmentTaylorLog, mixedAdjustmentShiftCoeff, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he : Real.exp (y+h) * Real.exp ((3/2 : ℝ)*(y+h)) =
      Real.exp ((5/2 : ℝ)*h) * (Real.exp y * Real.exp ((3/2 : ℝ)*y)) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  rw [← mul_assoc, he]
  ring

theorem mixedAdjustmentShift_eq {j : ℕ} {h : ℝ} (r' : MixedAdjustmentTrial T)
    (he : ∀ y, mixedAdjustmentLogProfile r' (y+h) = mixedAdjustmentTaylorLog r j h y) :
    mixedAdjustmentShift r j h = mixedAdjustmentProfile r' := by
  rw [← mixedLogLift_eq]
  exact congrArg mixedLogLift (funext fun y => (he (y-h)).symm.trans
    (congrArg (mixedAdjustmentLogProfile r') (sub_add_cancel y h)))

theorem mixedAdjustmentDirection_bound (r : MixedAdjustmentTrial T) (hT : T ≤ 1)
    {i : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ y, ‖iteratedDeriv i (mixedAdjustmentLogProfile r) y‖ ≤ B) :
    ∀ t > 0, |mixedAdjustmentDirection r i t| ≤ B := by
  intro t ht
  rw [mixedAdjustmentDirection, mixedLogLift, ite_eq_left ht]
  by_cases ht' : t ≤ 1
  · rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    have hle := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonneg_of_nonpos (by norm_num : (0 : ℝ) ≤ 3/2) (Real.log_nonpos ht.le ht'))
    exact (mul_le_of_le_one_left (abs_nonneg _) hle).trans (h _)
  · have hzero : T < Real.exp (Real.log t) := by
      rw [Real.exp_log ht]
      exact hT.trans_lt (lt_of_not_ge ht')
    rw [mixedAdjustmentLogProfile_exterior _ _ hzero, mul_zero, abs_zero]
    exact hB

theorem MixedLogRegular.shift_continuous (hr : MixedLogRegular r) (j : ℕ) (h : ℝ) :
    Continuous (fun y => mixedAdjustmentTaylorLog r j h (y-h)) := by
  unfold mixedAdjustmentTaylorLog
  exact continuous_finsetSum _ fun i _ =>
    continuous_const.mul ((hr.contDiff_jet i).continuous.comp (continuous_id.sub continuous_const))

/-- An open two-sided germ of bounded physical profiles suffices for
differentiating the group. Its negative half represents admissible trials. -/
theorem MixedLogRegular.eventually_shift_bound (hr : MixedLogRegular r) (hT : T < 1)
    (hstrict : ‖r.val‖ < 1) {j : ℕ} (hj : 0 < j) :
    ∀ᶠ h in 𝓝 (0 : ℝ), ∀ t > 0, |mixedAdjustmentShift r j h t| ≤ 1 := by
  obtain ⟨D,hD,hJet⟩ := hr.bounds j
  let e (h : ℝ) := ∑ i ∈ Finset.range j, |h^i / (i.factorial : ℝ)| *
    (if i = 0 then ‖r.val‖ else D)
  have he : Continuous e := by unfold e; fun_prop
  have he₀ : e 0 < 1 := by
    unfold e
    rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr hj)]
    · simpa using hstrict
    · intro i _ hi
      simp [zero_pow hi]
  have ht : ∀ᶠ h : ℝ in 𝓝 0, T < Real.exp (-h) :=
    (Real.continuous_exp.comp continuous_neg).continuousAt.eventually
      (Ioi_mem_nhds (by simpa using hT : T < Real.exp (-(0 : ℝ))))
  filter_upwards [he.continuousAt.eventually (Iio_mem_nhds he₀),ht] with h hh hT' t ht'
  rw [mixedAdjustmentShift, mixedLogLift, ite_eq_left ht']
  by_cases ht₁ : t ≤ 1
  · have hle := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonneg_of_nonpos (by norm_num : (0 : ℝ) ≤ 3/2) (Real.log_nonpos ht'.le ht₁))
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    refine (mul_le_of_le_one_left (abs_nonneg _) hle).trans (le_trans ?_ (le_of_lt hh))
    unfold mixedAdjustmentTaylorLog
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
    rw [abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    split
    next hi =>
      subst i
      rw [iteratedDeriv_zero]
      exact r.val.norm_coe_le_norm _
    next => exact hJet _ (Finset.mem_range.mp hi).le _
  · have hy : T < Real.exp (Real.log t - h) :=
      hT'.trans_le (Real.exp_le_exp.mpr (by linarith [Real.log_pos (lt_of_not_ge ht₁)]))
    simp [mixedAdjustmentTaylorLog, mixedAdjustmentLogProfile_exterior r _ hy]

end QG.Scalar.Scattering
