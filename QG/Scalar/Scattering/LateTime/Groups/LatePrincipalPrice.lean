import QG.Scalar.Scattering.LateTime.Groups.LateLiftSign
import QG.Scalar.Scattering.LateTime.Groups.LateLiftPrincipal
import QG.Scalar.Scattering.Products.OrderedCollisionSupport
import QG.Scalar.Scattering.Shifts.SoftShiftReach

/-! A width-uniform principal norm and reachability under angular sums. -/

noncomputable section
open Filter MeasureTheory Set ContinuousLinearMap
open scoped InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Canonical LogMass

open private lowerClock_rawColumn from QG.Scalar.Scattering.LowerClock.LowerClockAppliedForm
open private lateRadialColumn_ae from QG.Scalar.Scattering.LateTime.Groups.LateConservingSlot
open private lowerClock_cut_contract from QG.Scalar.Scattering.LowerClock.LowerClockOccupationTail
open private softShift_supported_of_test from QG.Scalar.Scattering.Shifts.SoftShiftReach

private theorem late_principal_column_le {c : Constants} {x : Realized c}
    (ϑ : Cutoff) (w : ℝ) (m n : ℕ) (a : Spins n) (i : Spins (2+m)) (u : x.H.E) (t : ℝ) :
    ‖lateRadialColumn ϑ w m n a i t u‖ ≤ occupationRadialBound ϑ * ‖u‖ := by
  have h : ‖lateRadialColumn ϑ w m n a i t u‖ ≤
      radialMultiplierBound ϑ * ‖lowerClock_rawColumn ϑ m n a i u‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [lateRadialColumn_ae ϑ w m n a i u t] with z hz
    rw [hz]
    dsimp only
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (norm_radialMultiplier_le ϑ w _) (norm_nonneg _)
  exact h.trans ((mul_le_mul_of_nonneg_left (lateRawColumn_le ϑ m n a i u)
    (radialMultiplierBound_nonneg ϑ)).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (norm_nonneg _)) (norm_nonneg _)))

/-- The conserving principal has the angular price times its radial multiplier
bound and the exact spin cost, uniformly in the width and formation date. -/
theorem LateLift.principal_norm {c : Constants} {x : Realized c} {p : Packets x} {m l n : ℕ}
    {K : KernelRS (2+m) (2+l)} {B : ℝ} (H : LateLift p K B n)
    (ϑ : LogMass.Cutoff) (w : ℝ) (L : ℕ) (t : ℝ) :
    ‖H.principal ϑ w L t‖ ≤ lateSpinCost (2+m) (2+l) n * H.price * (occupationRadialBound ϑ / 2) := by
  have hs : 0 ≤ lateSpinCost (2+m) (2+l) n := by unfold lateSpinCost; positivity
  have hH := H.nonneg
  have hO := occupationRadialBound_nonneg ϑ
  apply opNorm_le_bound _ (by positivity)
  intro u
  let v := H.principal ϑ w L t u
  by_cases hz : v = 0
  · change ‖v‖ ≤ _
    rw [hz, norm_zero]
    positivity
  have hD (a : Spins n) (i : Spins (2+m)) :
      ‖lateRadialColumn ϑ w m n a i t (LowerClock.cut x B L u) -
        (0 : ℂ) • lowerClock_rawColumn ϑ m n a i (LowerClock.cut x B L u)‖ ≤
          occupationRadialBound ϑ * ‖u‖ := by
    rw [zero_smul, sub_zero]
    exact (late_principal_column_le ϑ w m n a i (LowerClock.cut x B L u) t).trans
      (mul_le_mul_of_nonneg_left (lowerClock_cut_contract B L u) hO)
  have h := H.compare_sign ϑ w L t u v 0 hD
  simp only [neg_zero, zero_div, zero_mul, sub_zero] at h
  change ‖⟪v,v⟫_ℂ‖ ≤ _ at h
  rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm, pow_two] at h
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hz)
  exact h.trans_eq (by ring)

private theorem lateTransfer_of_hasSum {c : Constants} {x : Realized c} {d : ℕ}
    {T : ℕ → Op x.H} {S : Op x.H} (hs : HasSum T S) (h : ∀ j, LateTransfer x d (T j)) :
    LateTransfer x d S := by
  intro N P hP hN u hu
  let Q := degreeReachable c d N P
  apply softShift_supported_of_test (Q := Q) (degreeReachable_perm_mem P d N)
    (fun n => (degreeReachable_compact (c := c) hP d N n).isClosed.measurableSet)
  intro v hv
  let ev : Op x.H →L[ℂ] ℂ := (innerSL ℂ v).comp (ContinuousLinearMap.apply ℂ x.H.E u)
  have hsum : HasSum (fun j => ⟪v,T j u⟫_ℂ) ⟪v,S u⟫_ℂ := ev.hasSum hs
  have hz (j : ℕ) : ⟪v,T j u⟫_ℂ = 0 :=
    collisionWaveSupported_inner_eq_zero (h j hP hN hu) hv (fun _ => disjoint_compl_right)
  exact hsum.unique (hasSum_zero.congr_fun hz)

theorem LateTransfer.tsum {c : Constants} {x : Realized c} {d : ℕ} {T : ℕ → Op x.H}
    (hs : Summable T) (h : ∀ j, LateTransfer x d (T j)) : LateTransfer x d (∑' j, T j) :=
  lateTransfer_of_hasSum hs.hasSum h

theorem LateTransfer.adjoint_tsum {c : Constants} {x : Realized c} {d : ℕ} {T : ℕ → Op x.H}
    (hs : Summable T) (h : ∀ j, LateTransfer x d (T j).adjoint) :
    LateTransfer x d (∑' j, T j).adjoint := by
  have ha : HasSum (fun j => (T j).adjoint) (∑' j, T j).adjoint := by
    have hlim := (ContinuousLinearMap.adjoint.continuous.tendsto (∑' j, T j)).comp hs.hasSum
    change Tendsto (fun s : Finset ℕ => (∑ j ∈ s, T j).adjoint) _ _ at hlim
    simpa only [HasSum, map_sum] using hlim
  intro N P hP hN u hu
  exact lateTransfer_of_hasSum ha h hP hN hu

end QG.Scalar.Scattering
