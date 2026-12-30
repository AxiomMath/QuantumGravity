import QG.Scalar.Scattering.LateTime.Groups.LateConservingSlot
import QG.Scalar.Scattering.LateTime.Groups.LateCartesianPull
import QG.Scalar.Scattering.LateTime.Groups.LateSpinPull

/-! The quantitative comparison at a single matrix entry, in output
norm. The radial derivatives are all taken on the incident side of the
pairing, before and after the conserving angular integral. -/

noncomputable section
open MeasureTheory Filter ContinuousLinearMap
open scoped InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Recognition Canonical.LogMass

open private lowerClock_screenedColumns from QG.Scalar.Scattering.LowerClock.LowerClockCartesianReturn
open private lowerClock_cartesianRow lowerClock_rawColumn lowerClock_conjugateColumn
  from QG.Scalar.Scattering.LowerClock.LowerClockAppliedForm
open private LowerClockSlotBound lowerClock_slotForm from QG.Scalar.Scattering.LowerClock.LowerClockSlotForm
open private lowerClock_slotGenerator from QG.Scalar.Scattering.LowerClock.LowerClockSlotLimit

variable {c : Constants} {x : Realized c} {m l n : ℕ}

private theorem lateSlot_error_of_dual (p : Packets x) (K : KernelRS (2+m) (2+l))
    (ϑ : Cutoff) {w : ℝ} (hw : WidthValid (some w)) (a : Spins n)
    (i : Spins (2+m)) (j : Spins (2+l)) {C : ℝ} (hC : LowerClockSlotBound p K n i j C)
    (hC₀ : 0 ≤ C) (t : ℝ) (u : x.H.E)
    (B : Spins (2+l) → RadialProductL2 (activeSpectatorRestMeasure l n))
    (hB : ∀ y : lowerClock_screenedColumns l n,
      ⟪lowerClock_cartesianRow c ϑ l n j y,
        fieldSlotOperator p K n i j hC (lowerClock_rawColumn ϑ m n a i u)⟫_ℂ =
        ∑ k, ⟪y.val k,B k⟫_ℂ) :
    ‖delayFreeConjugate x (lowerClock_slotGenerator p K ϑ w a i j hC) t u -
      lateSlot p K ϑ w a i j hC t u‖ ≤
      (lateRadialError c ϑ w l n t B +
        C * lateRadialError c ϑ w m n t (activeSpectatorRestHalfDensity ϑ m n u a)) / 4 := by
  let Q := lowerClock_slotForm p K n i j hC
  let U := lowerClock_rawColumn ϑ m n a i u
  let d := lowerClock_conjugateColumn ϑ w m n a i t u - lateRadialColumn ϑ w m n a i t u
  let Y := delayFreeConjugate x (lowerClock_slotGenerator p K ϑ w a i j hC) t u -
    lateSlot p K ϑ w a i j hC t u
  let E := lateRadialError c ϑ w m n t (activeSpectatorRestHalfDensity ϑ m n u a)
  let F := lateRadialError c ϑ w l n t B
  have hE : 0 ≤ E := Real.sqrt_nonneg _
  have hF : 0 ≤ F := Real.sqrt_nonneg _
  have hinner (v : x.H.E) : ‖⟪v,Y⟫_ℂ‖ ≤ (F + C*E)/4 * ‖v‖ := by
    let V := lowerClock_rawColumn ϑ l n a j v
    let e := lowerClock_conjugateColumn ϑ w l n a j t v - lateRadialColumn ϑ w l n a j t v
    have h₁ : ‖Q U e‖ ≤ ‖v‖ * F := by
      rw [show Q U e = _ from (fieldSlotOperator_inner p K n i j hC U e).symm]
      exact lateRadialColumn_dual_le ϑ w l n a j t v _ B hB
    have h₂ : ‖Q d V‖ ≤ C * E * ‖v‖ := by
      refine (hC d V).2.trans ?_
      exact mul_le_mul (mul_le_mul_of_nonneg_left (lateRadialColumn_le ϑ w m n a i t u) hC₀)
        (lateRawColumn_le ϑ l n a j v) (norm_nonneg _) (mul_nonneg hC₀ hE)
    unfold Y
    rw [lateSlot_error_inner p K ϑ w a i j hC t hw u v, norm_div,
      show ‖(4 : ℂ)‖ = 4 by norm_num]
    refine (div_le_div_of_nonneg_right ((norm_sub_le _ _).trans (add_le_add h₁ h₂))
      (by norm_num : (0 : ℝ) ≤ 4)).trans_eq ?_
    ring
  change ‖Y‖ ≤ (F + C*E)/4
  by_cases hY : Y = 0
  · rw [hY,norm_zero]
    positivity
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hY)
  have h := hinner Y
  rw [inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,abs_norm,pow_two] at h
  exact h

variable (p : Packets x) (K : KernelRS (2+m) (2+l)) (ϑ : Cutoff)
  (a : Spins n) (i : Spins (2+m)) (j : Spins (2+l))
  {C : ℝ} (hC : LowerClockSlotBound p K n i j C)

/-- Explicit dual column for the angular output. It includes the physical
Jacobian, the log-mass half density and the inverse spin transport. -/
def lateAngularColumn (u : x.H.E) (k : Spins (2+l)) :
    RadialProductL2 (activeSpectatorRestMeasure l n) :=
  lateSpinPull ϑ l n k j (lateCartesianPull c ϑ l n
    (fieldSlotOperator p K n i j hC (lowerClock_rawColumn ϑ m n a i u)))

theorem lateAngularColumn_inner (u : x.H.E) (y : lowerClock_screenedColumns l n) :
    ⟪lowerClock_cartesianRow c ϑ l n j y,
      fieldSlotOperator p K n i j hC (lowerClock_rawColumn ϑ m n a i u)⟫_ℂ =
      ∑ k, ⟪y.val k, lateAngularColumn p K ϑ a i j hC u k⟫_ℂ := by
  let z := fieldSlotOperator p K n i j hC (lowerClock_rawColumn ϑ m n a i u)
  let T := lateCartesianPull c ϑ l n
  exact (T.inner_map_map (lowerClock_cartesianRow c ϑ l n j y) z).symm.trans
    (lateSpinPull_inner ϑ l n j y.val _ (T z) (lateCartesianPull_row c ϑ l n j y))

theorem lateSlot_error (hC₀ : 0 ≤ C) {w : ℝ} (hw : WidthValid (some w)) (t : ℝ)
    (u : x.H.E) :
    ‖delayFreeConjugate x (lowerClock_slotGenerator p K ϑ w a i j hC) t u -
      lateSlot p K ϑ w a i j hC t u‖ ≤
      (lateRadialError c ϑ w l n t (lateAngularColumn p K ϑ a i j hC u) +
        C * lateRadialError c ϑ w m n t (activeSpectatorRestHalfDensity ϑ m n u a)) / 4 :=
  lateSlot_error_of_dual p K ϑ hw a i j hC hC₀ t u _ (lateAngularColumn_inner p K ϑ a i j hC u)

/-- Both orders of the physical principal value at either date. The same
bound holds for all widths, down to zero from above. -/
theorem lateSlot_compare (hC₀ : 0 ≤ C) {w : ℝ} (hw : WidthValid (some w))
    {t N : ℝ} (hN : 1 ≤ N) (ht : N^3 ≤ |t/c.hbar|) (u : x.H.E)
    {D F : ℝ} (hD : LateRadialJets ϑ m n (activeSpectatorRestHalfDensity ϑ m n u a) D)
    (hF : LateRadialJets ϑ l n (lateAngularColumn p K ϑ a i j hC u) F) :
    ‖delayFreeConjugate x (lowerClock_slotGenerator p K ϑ w a i j hC) t u -
      lateSlot p K ϑ w a i j hC t u‖ ≤ (F + C*D) / (4*N) := by
  refine (lateSlot_error p K ϑ a i j hC hC₀ hw t u).trans ?_
  refine (div_le_div_of_nonneg_right (add_le_add (hF.le hw hN ht)
    (mul_le_mul_of_nonneg_left (hD.le hw hN ht) hC₀)) (by norm_num : (0 : ℝ) ≤ 4)).trans_eq ?_
  ring

end QG.Scalar.Scattering
