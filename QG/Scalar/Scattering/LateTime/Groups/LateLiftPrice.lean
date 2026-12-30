import QG.Scalar.Scattering.LateTime.Groups.LateLiftPrincipal
import QG.Scalar.Scattering.LateTime.Groups.BoundedKernelColumns
import QG.Scalar.Scattering.LowerClock.LowerClockSpectatorBound

/-! A common angular price controls both radial orders with their two
actual cut packet norms. In particular the width does not enter the bound. -/

noncomputable section
open MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Canonical LogMass

open private L2_norm_sq_eq_integral from QG.Scalar.Scattering.LateTime.Groups.BoundedKernelColumns
open private lowerClock_cutKernel from QG.Scalar.Scattering.LowerClock.LowerClockSlotBounds
open private lowerClock_slotGenerator lowerClock_slotGenerator_free_inner
  from QG.Scalar.Scattering.LowerClock.LowerClockSlotLimit
open private lowerClock_slotForm from QG.Scalar.Scattering.LowerClock.LowerClockSlotForm
open private lowerClock_rawColumn lowerClock_conjugateColumn
  from QG.Scalar.Scattering.LowerClock.LowerClockAppliedForm
open private lowerClock_pvColumn_ae lowerClock_free_zero
  from QG.Scalar.Scattering.LowerClock.LowerClockColumnFree
open private lowerClock_cut_contract from QG.Scalar.Scattering.LowerClock.LowerClockOccupationTail

variable {c : Constants} {x : Realized c} {m l n : ℕ}

private theorem late_pv_column (ϑ : Cutoff) {w : ℝ} (hw : WidthValid (some w))
    (a : Spins n) (i : Spins (2+m)) (u : x.H.E) :
    ‖lowerClock_conjugateColumn ϑ w m n a i 0 u‖ ≤ occupationRadialBound ϑ * ‖u‖ := by
  refine le_trans ?_ (lowerClock_radialSpectator_sqrtIntegral_le ϑ hw m n u a i)
  refine le_of_eq ?_
  nth_rw 1 [← Real.sqrt_sq (norm_nonneg (lowerClock_conjugateColumn ϑ w m n a i 0 u))]
  rw [L2_norm_sq_eq_integral]
  congr 1
  exact integral_congr_ae ((lowerClock_pvColumn_ae ϑ hw m n a i u).mono fun _ hz =>
    congrArg (fun y : ℂ => ‖y‖^2) hz)

namespace LateLift

variable {p : Packets x} {K : KernelRS (2+m) (2+l)} {B w : ℝ}
  (H : LateLift p K B n) (ϑ : Cutoff)

private theorem slot_price (hw : WidthValid (some w))
    (a : Spins n) (i : Spins (2+m)) (j : Spins (2+l)) (u v : x.H.E) :
    let M := lowerClock_cutKernel (gateActiveCap c B n) K
    ‖⟪v, lowerClock_slotGenerator p M ϑ w a i j (H.slot i j) u⟫_ℂ‖ ≤
      H.price * (occupationRadialBound ϑ * ‖u‖ * ‖v‖ / 2) := by
  intro M
  let Q := lowerClock_slotForm p M n i j (H.slot i j)
  let U := lowerClock_rawColumn ϑ m n a i u
  let V := lowerClock_rawColumn ϑ l n a j v
  let X := lowerClock_conjugateColumn ϑ w m n a i 0 u
  let Y := lowerClock_conjugateColumn ϑ w l n a j 0 v
  have he : ⟪v,lowerClock_slotGenerator p M ϑ w a i j (H.slot i j) u⟫_ℂ =
      (Q U Y - Q X V) / 4 := by
    simpa only [delayFreeConjugate_apply,neg_zero,lowerClock_free_zero,one_apply_eq_self] using
      lowerClock_slotGenerator_free_inner p M ϑ hw a i j (H.slot i j) 0 u v
  have h₁ : ‖Q U Y‖ ≤ H.price * ‖u‖ * (occupationRadialBound ϑ * ‖v‖) :=
    (H.slot i j U Y).2.trans
      (mul_le_mul (mul_le_mul_of_nonneg_left (lateRawColumn_le ϑ m n a i u) H.nonneg)
        (late_pv_column ϑ hw a j v) (norm_nonneg _) (mul_nonneg H.nonneg (norm_nonneg _)))
  have h₂ : ‖Q X V‖ ≤ H.price * (occupationRadialBound ϑ * ‖u‖) * ‖v‖ :=
    (H.slot i j X V).2.trans
      (mul_le_mul (mul_le_mul_of_nonneg_left (late_pv_column ϑ hw a i u) H.nonneg)
        (lateRawColumn_le ϑ l n a j v) (norm_nonneg _)
        (mul_nonneg H.nonneg (mul_nonneg (occupationRadialBound_nonneg ϑ) (norm_nonneg _))))
  rw [he,norm_div,show ‖(4 : ℂ)‖ = 4 by norm_num]
  exact (div_le_div_of_nonneg_right ((norm_sub_le _ _).trans (add_le_add h₁ h₂))
    (by norm_num : (0:ℝ) ≤ 4)).trans_eq (by ring)

/-- Absolute estimate for the physical lifted form with no loss in arity. -/
theorem lifted_le (hw : WidthValid (some w)) (L : ℕ) (u v : x.H.E) :
    let U := LowerClock.cut x B L u
    let V := LowerClock.cut x B L v
    ‖RadialForms.lifted x (RadialForms.active p ϑ (some w) K) n U V‖ ≤
      lateSpinCost (2+m) (2+l) n * H.price * (occupationRadialBound ϑ * ‖U‖ * ‖V‖ / 2) := by
  intro U V
  rw [← H.active_inner ϑ w L hw u v,active,lateLiftSum_inner,norm_mul]
  calc
    _ ≤ ‖(RadialForms.coefficient (2+m) (2+l) n : ℂ)‖ *
        ∑ _a : Spins n, ∑ _i : Spins (2+m), ∑ _j : Spins (2+l),
          H.price * (occupationRadialBound ϑ * ‖U‖ * ‖V‖ / 2) := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      exact H.slot_price ϑ hw a i j U V
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, lateSpinCost]
      ring

theorem active_norm (hw : WidthValid (some w)) (L : ℕ) :
    ‖H.active ϑ w L‖ ≤ lateSpinCost (2+m) (2+l) n * H.price * (occupationRadialBound ϑ / 2) := by
  have hs : 0 ≤ lateSpinCost (2+m) (2+l) n := by unfold lateSpinCost; positivity
  have hH := H.nonneg
  have hO := occupationRadialBound_nonneg ϑ
  apply opNorm_le_bound _ (by positivity)
  intro u
  let v := H.active ϑ w L u
  by_cases hz : v = 0
  · change ‖v‖ ≤ _
    rw [hz,norm_zero]
    positivity
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hz)
  have h := H.lifted_le ϑ hw L u v
  dsimp only at h
  rw [← H.active_inner ϑ w L hw u v] at h
  change ‖⟪v,v⟫_ℂ‖ ≤ _ at h
  rw [inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,abs_norm,pow_two] at h
  refine h.trans ?_
  calc
    _ ≤ lateSpinCost (2+m) (2+l) n * H.price * (occupationRadialBound ϑ * ‖u‖ * ‖v‖ / 2) := by
      gcongr <;> exact lowerClock_cut_contract B L _
    _ = _ := by ring

end LateLift

end QG.Scalar.Scattering
