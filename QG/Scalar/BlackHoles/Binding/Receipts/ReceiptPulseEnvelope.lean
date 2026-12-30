import QG.Scalar.BlackHoles.Binding.Receipts.ReceiptPulseComparison
import QG.Scalar.BlackHoles.Binding.Receipts.ReceiptPulseInvolution
import QG.Scalar.BlackHoles.Binding.Receipts.ReceiptBoundedEvolution
import Mathlib.Analysis.Calculus.BumpFunction.Normed

/-! The fixed normalized envelope of a receipt pulse of duration `1 / R`. -/

noncomputable section

open MeasureTheory Set
open scoped Interval

namespace QG.Scalar.Binding.ReceiptPulseEnvelope

open QG.ScalarModel QG.Recognition ReceiptPulsePath

private def bump : ContDiffBump (1 / 2 : ℝ) :=
  ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩

/-- One fixed envelope for all marks, radii, branches and input columns. -/
def profile : ℝ → ℝ := bump.normed volume

theorem profile_smooth (n : ℕ∞) : ContDiff ℝ n profile := bump.contDiff_normed

theorem profile_nonnegative (t : ℝ) : 0 ≤ profile t := bump.nonneg_normed t

theorem profile_support : tsupport profile = Icc (1 / 4) (3 / 4 : ℝ) := by
  rw [profile, bump.tsupport_normed_eq]
  ext t
  rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
  change -(1 / 4 : ℝ) ≤ t - 1 / 2 ∧ t - 1 / 2 ≤ 1 / 4 ↔ 1 / 4 ≤ t ∧ t ≤ 3 / 4
  exact ⟨fun h => ⟨by linarith [h.1], by linarith [h.2]⟩,
    fun h => ⟨by linarith [h.1], by linarith [h.2]⟩⟩

theorem profile_unit : (∫ t in (0 : ℝ)..1, profile t) = 1 := by
  rw [intervalIntegral.integral_eq_integral_of_support_subset]
  · exact bump.integral_normed
  · intro t ht
    have hs : t ∈ tsupport profile := subset_closure ht
    rw [profile_support] at hs
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩

/-- A fixed upper bound on the positive unit-area envelope. -/
def peak : ℝ := (∫ t, bump t)⁻¹

theorem peak_pos : 0 < peak := inv_pos.mpr bump.integral_pos

theorem profile_le_peak (t : ℝ) : profile t ≤ peak := by
  change bump t / (∫ s, bump s) ≤ (∫ s, bump s)⁻¹
  rw [div_eq_mul_inv]
  exact mul_le_of_le_one_left (inv_nonneg.mpr bump.integral_pos.le) (bump.le_one (x := t))

/-- The variation of the fixed envelope is independent of the apparatus. -/
def variation : ℝ := ∫ t in (0 : ℝ)..1, |deriv profile t|

theorem variation_nonneg : 0 ≤ variation :=
  intervalIntegral.integral_nonneg (by norm_num) fun _ _ => abs_nonneg _

/-- The physical envelope starts at `a` and has duration `R⁻¹`. -/
def envelope (R a t : ℝ) : ℝ := R * profile (R * (t - a))

theorem envelope_smooth (R a : ℝ) (n : ℕ∞) : ContDiff ℝ n (envelope R a) :=
  contDiff_const.mul ((profile_smooth n).comp (by fun_prop))

theorem envelope_nonnegative {R : ℝ} (hR : 0 ≤ R) (a t : ℝ) : 0 ≤ envelope R a t :=
  mul_nonneg hR (profile_nonnegative _)

theorem envelope_le_peak {R : ℝ} (hR : 0 ≤ R) (a t : ℝ) : |envelope R a t| ≤ R * peak := by
  rw [abs_of_nonneg (envelope_nonnegative hR a t)]
  exact mul_le_mul_of_nonneg_left (profile_le_peak _) hR

theorem envelope_support {R : ℝ} (hR : 0 < R) (a : ℝ) :
    tsupport (envelope R a) ⊆ Icc (a + 1 / (4 * R)) (a + 3 / (4 * R)) := by
  apply closure_minimal _ isClosed_Icc
  intro t ht
  have hp : R * (t - a) ∈ Function.support profile := by
    change profile (R * (t - a)) ≠ 0
    exact fun hz => ht (by simp [envelope, hz])
  have hs : R * (t - a) ∈ tsupport profile := subset_closure hp
  rw [profile_support] at hs
  have h₁ : 1 / (4 * R) ≤ t - a := by
    apply (div_le_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 4) hR)).mpr
    linarith [hs.1]
  have h₂ : t - a ≤ 3 / (4 * R) := by
    apply (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 4) hR)).mpr
    linarith [hs.2]
  exact ⟨by linarith, by linarith⟩

theorem envelope_strict_support {R : ℝ} (hR : 0 < R) (a : ℝ) :
    tsupport (envelope R a) ⊆ Ioo a (a + R⁻¹) := by
  intro t ht
  obtain ⟨hl, hu⟩ := envelope_support hR a ht
  refine ⟨lt_of_lt_of_le (lt_add_of_pos_right _ (by positivity)) hl, hu.trans_lt ?_⟩
  apply add_lt_add_right
  rw [← one_div]
  apply (div_lt_div_iff₀ (by positivity) hR).mpr
  linarith

private theorem affine_start (R a : ℝ) : R * a + -(R * a) = 0 := add_neg_cancel _

private theorem affine_stop {R : ℝ} (hR : 0 < R) (a : ℝ) :
    R * (a + R⁻¹) + -(R * a) = 1 := by
  rw [mul_add, mul_inv_cancel₀ hR.ne']
  ring

theorem envelope_unit {R : ℝ} (hR : 0 < R) (a : ℝ) :
    (∫ t in a..a + R⁻¹, envelope R a t) = 1 := by
  simp only [envelope, intervalIntegral.integral_const_mul, mul_sub]
  simp only [sub_eq_add_neg]
  rw [← smul_eq_mul, intervalIntegral.smul_integral_comp_mul_add,
    affine_start, affine_stop hR, profile_unit]

theorem envelope_derivative (R a t : ℝ) :
    deriv (envelope R a) t = R ^ 2 * deriv profile (R * (t - a)) := by
  have h₀ : HasDerivAt (fun s : ℝ => R * (s - a)) R t := by
    simpa using ((hasDerivAt_id t).sub_const a).const_mul R
  have h₁ := ((profile_smooth 1).differentiable (by norm_num) (R * (t - a))).hasDerivAt
  have h := ((h₁.comp t h₀).const_mul R).deriv
  change deriv (envelope R a) t = _ at h
  rw [h]
  ring

theorem envelope_variation {R : ℝ} (hR : 0 < R) (a : ℝ) :
    (∫ t in a..a + R⁻¹, |deriv (envelope R a) t|) = R * variation := by
  simp only [envelope_derivative, abs_mul, abs_of_nonneg (sq_nonneg R), mul_sub]
  simp only [sub_eq_add_neg, intervalIntegral.integral_const_mul, pow_two, mul_assoc]
  have he := intervalIntegral.smul_integral_comp_mul_add
    (fun q => |deriv profile q|) (a := a) (b := a + R⁻¹) R (-(R * a))
  rw [affine_start, affine_stop hR] at he
  change R * (∫ t in a..a + R⁻¹, |deriv profile (R * t + -(R * a))|) = variation at he
  rw [he]

section Receipt

open QG.ScalarModel.BH QG.ScalarModel.BH.Body QG.Canonical.ExchangeAdmission
open ReceiptPulseComparison ReceiptPulseInvolution

variable {c : Constants} {x : Realized c} {F : Barrier} {s : Span F}
  {R T a₀ a₁ : ℝ} {L : Catch s R T a₀ a₁} {H : Null.Harmonics}

/-- The fixed coefficient in the comparison of a pulse prefix. -/
def comparisonConstant (c : Constants) : ℝ :=
  (1 + Real.pi * peak / 2) * Real.exp (Real.pi * peak) / c.hbar

theorem comparisonConstant_nonneg (c : Constants) : 0 ≤ comparisonConstant c := by
  unfold comparisonConstant
  exact div_nonneg (mul_nonneg (by have := peak_pos; positivity) (Real.exp_pos _).le) c.quantum.le

/-- A common bound on all prefixes of the same scaled positive pulse. -/
theorem prefix_error (W : Swap x H L) (Q : FreeCharge W) (hR : 0 < R)
    {a t e : ℝ} (ht : t ≤ a + R⁻¹) {U : Unitary W.kit.H W.kit.H}
    (hU : Function.Involutive U) {X : ℝ → Unitary W.kit.H W.kit.H}
    (hX : Evolved W.kit (drive U c.hbar (envelope R a)) a t X)
    {u y z : W.kit.H.E} (hy : Graph Q.total.operator u y) (hz : Graph Q.total.operator (U u) z) :
    ‖X t u - forward c.hbar (t - a) e • isolated U (envelope R a) a u t‖ ≤
      comparisonConstant c / R * (‖y - e • u‖ + ‖z - e • U u‖) := by
  let E := ‖y - e • u‖ + ‖z - e • U u‖
  let T := t - a
  let B := Real.pi * c.hbar * (R * peak)
  let d := T / c.hbar * E
  let μ := B / c.hbar * T
  let k := Real.pi * peak
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hT : 0 ≤ T := sub_nonneg.mpr hX.1
  have hTd : T ≤ R⁻¹ := by dsimp [T]; linarith
  have hB : 0 ≤ B := mul_nonneg (mul_nonneg Real.pi_pos.le c.quantum.le) (mul_nonneg hR.le peak_pos.le)
  have hμ₀ : 0 ≤ μ := mul_nonneg (div_nonneg hB c.quantum.le) hT
  have hμ : μ ≤ k := by
    calc
      μ ≤ B / c.hbar * R⁻¹ := mul_le_mul_of_nonneg_left hTd (div_nonneg hB c.quantum.le)
      _ = k := by dsimp [B, k]; field_simp [hR.ne', c.quantum.ne']
  have hscale : 0 ≤ R⁻¹ / c.hbar * E :=
    mul_nonneg (div_nonneg (inv_nonneg.mpr hR.le) c.quantum.le) hE
  have hk : 0 ≤ k := hμ₀.trans hμ
  have hd : d ≤ R⁻¹ / c.hbar * E :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hTd c.quantum.le) hE
  have h := partial_error_of_graph W Q (e := e) hU hX (envelope_smooth R a 0).continuous
    (mul_nonneg hR.le peak_pos.le) (fun r _ => envelope_le_peak hR.le a r) hy hz
  change _ ≤ (d + d * (B / 2) * T / c.hbar) * Real.exp μ at h
  calc
    _ ≤ (d + d * (B / 2) * T / c.hbar) * Real.exp μ := h
    _ = d * (1 + μ / 2) * Real.exp μ := by dsimp [μ]; ring
    _ ≤ (R⁻¹ / c.hbar * E) * (1 + k / 2) * Real.exp k := by gcongr
    _ = comparisonConstant c / R * E := by
      unfold comparisonConstant k
      ring

/-- One positive pulse and one actual ordered evolution per apparatus and mark.
The endpoint estimate is uniform in the tested column and central energy. -/
theorem exists_pulse (W : Swap x H L) (Q : FreeCharge W) (hR : 0 < R)
    (physical : Bool) (a : ℝ) :
    let b := a + R⁻¹
    let V := drive (branch W physical) c.hbar (envelope R a)
    let C := comparisonConstant c
    ∃ X : ℝ → Unitary W.kit.H W.kit.H,
      Evolved W.kit V a b X ∧
      (∀ t, 0 ≤ V t ∧ ‖V t‖ ≤ Real.pi * c.hbar * (R * peak)) ∧
      (∀ u : W.kit.H.E, ‖u‖ = 1 →
        let g := fun t => |(ev (X t u) (deriv V t)).re|
        IntervalIntegrable g volume a b ∧
          (∫ t in a..b, g t) ≤ Real.pi * c.hbar * (R * variation)) ∧
      ∀ (e : ℝ) {u y z : W.kit.H.E},
        Graph Q.total.operator u y → Graph Q.total.operator (branch W physical u) z →
        ‖X b u - forward c.hbar R⁻¹ e • branch W physical u‖ ≤
          C / R * (‖y - e • u‖ + ‖z - e • branch W physical u‖) := by
  let b := a + R⁻¹
  let φ := envelope R a
  let U := branch W physical
  let V := drive U c.hbar φ
  have hab : a ≤ b := le_add_of_nonneg_right (inv_nonneg.mpr hR.le)
  have hU := branch_involutive W hR physical
  have hφ : ContDiff ℝ 1 φ := envelope_smooth R a 1
  have hV : Continuous V := (continuous_const.mul hφ.continuous).smul continuous_const
  have hVp (t : ℝ) : 0 ≤ V t := drive_nonnegative U hU c.quantum.le
    (envelope_nonnegative hR.le a t)
  have hVn (t : ℝ) : ‖V t‖ ≤ Real.pi * c.hbar * (R * peak) :=
    (drive_norm_le U hU c.quantum.le φ t).trans
      (mul_le_mul_of_nonneg_left (envelope_le_peak hR.le a t) (mul_nonneg Real.pi_pos.le c.quantum.le))
  obtain ⟨X, hX, hXc⟩ := ReceiptBoundedEvolution.exists_evolved W hab hV.continuousOn
    (fun t _ => IsSelfAdjoint.of_nonneg (hVp t))
  refine ⟨X, hX, fun t => ⟨hVp t, hVn t⟩, ?_, ?_⟩
  · intro u hu
    simpa only [φ, b, envelope_variation hR] using absoluteWork_le U hU c.quantum.le hab φ hφ
      (fun t => X t u) (hXc u).continuousOn
      (fun t _ => ((X t).norm_map u).trans hu)
  · intro e u y z hy hz
    have h := prefix_error W Q hR (e := e) (t := b) le_rfl hU hX hy hz
    rw [show b - a = R⁻¹ by dsimp [b]; ring, isolated_end U (envelope_unit hR a)] at h
    exact h

end Receipt

end QG.Scalar.Binding.ReceiptPulseEnvelope
