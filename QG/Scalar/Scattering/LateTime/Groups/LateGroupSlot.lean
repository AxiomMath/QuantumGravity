import QG.Scalar.Scattering.LateTime.Groups.LateGroupColumn
import QG.Scalar.Scattering.LateTime.Groups.LateLiftPrice

/-! The fixed-energy angular operator is the common middle factor
of the two physical orders on a split wave. -/

noncomputable section
open ContinuousLinearMap
open scoped InnerProductSpace

namespace QG.Scalar.Scattering.LateLift
open ScalarModel Canonical LogMass

open private LowerClockCartesianL2 from QG.Scalar.Scattering.LowerClock.LowerClockAppliedForm
open private lowerClock_cutKernel from QG.Scalar.Scattering.LowerClock.LowerClockSlotBounds
open private lowerClock_slotGenerator lowerClock_slotGenerator_free_inner
  from QG.Scalar.Scattering.LowerClock.LowerClockSlotLimit
open private lowerClock_free_zero from QG.Scalar.Scattering.LowerClock.LowerClockColumnFree

set_option synthInstance.maxHeartbeats 150000

variable {c : Constants} {x : Realized c} {p : Packets x} {m l n N : ℕ}
    {K : KernelRS (2+m) (2+l)} {B : ℝ}

def angular (H : LateLift p K B n) (i : Spins (2+m)) (j : Spins (2+l)) :
    LowerClockCartesianL2 m n →L[ℂ] LowerClockCartesianL2 l n :=
  fieldSlotOperator p (lowerClock_cutKernel (gateActiveCap c B n) K) n i j (H.slot i j)

theorem angular_norm (H : LateLift p K B n) (i : Spins (2+m)) (j : Spins (2+l)) :
    ‖H.angular i j‖ ≤ H.price := by
  apply opNorm_le_bound _ H.nonneg
  intro u
  let y := H.angular i j u
  have h : ‖⟪y,y⟫_ℂ‖ ≤ H.price * ‖u‖ * ‖y‖ := by
    rw [show ⟪y,y⟫_ℂ = _ from fieldSlotOperator_inner p _ n i j (H.slot i j) u y]
    exact (H.slot i j u y).2
  rw [inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,abs_norm,pow_two] at h
  change ‖y‖ ≤ _
  by_cases hz : y = 0
  · rw [hz,norm_zero]
    exact mul_nonneg H.nonneg (norm_nonneg _)
  exact le_of_mul_le_mul_right h (norm_pos_iff.mpr hz)

def entry (H : LateLift p K B n) (ϑ : Cutoff) (w : ℝ) (N : ℕ)
    (a : Spins n) (i : Spins (2+m)) (j : Spins (2+l)) : Op x.H :=
  let P := LowerClock.cut x B N
  P.adjoint * lowerClock_slotGenerator p (lowerClock_cutKernel (gateActiveCap c B n) K)
    ϑ w a i j (H.slot i j) * P

theorem entry_eq (H : LateLift p K B n) (ϑ : Cutoff) {w : ℝ} (hw : WidthValid (some w))
    (N : ℕ) (a : Spins n) (i : Spins (2+m)) (j : Spins (2+l)) :
    H.entry ϑ w N a i j = (1/4 : ℂ) •
      ((lateGroupColumn x ϑ B N l n a j w).adjoint.comp
        ((H.angular i j).comp (lateGroupRaw x ϑ B N m n a i)) -
       (lateGroupRaw x ϑ B N l n a j).adjoint.comp
        ((H.angular i j).comp (lateGroupColumn x ϑ B N m n a i w))) := by
  let P := LowerClock.cut x B N
  apply ContinuousLinearMap.ext
  intro u
  apply ext_inner_left ℂ
  intro v
  simp only [entry,mul_apply_eq_comp,smul_apply,sub_apply,comp_apply,inner_smul_right,
    inner_sub_right,adjoint_inner_right,angular,fieldSlotOperator_inner]
  have h := lowerClock_slotGenerator_free_inner p _ ϑ hw a i j (H.slot i j) 0 (P u) (P v)
  simpa only [delayFreeConjugate_apply,neg_zero,lowerClock_free_zero,one_apply_eq_self,
    lateGroupRaw,lateGroupColumn,comp_apply,P,div_eq_mul_inv,one_mul,mul_one,mul_comm _ (4:ℂ)⁻¹] using h

set_option maxHeartbeats 1050000 in
theorem active_pass {ι : Type} {A : ι → KernelRS (2+m) (2+l)}
    (H : ∀ k, LateLift p (A k) B n) (ϑ : Cutoff) (w : ι → ℝ)
    (hw : ∀ k, WidthValid (some (w k))) (hB : 0 < B) (hm : 2+m+n ≤ N) (hl : 2+l+n ≤ N)
    (h : ∀ i j, LatePass (lateGroupModes c m n) (LateGroupSum c l n)
      (fun k => (H k).angular i j)) :
    LatePass (LateManyWave x N) (LateManyWave x N) (fun k => (H k).active ϑ (w k) N) := by
  have hP := late_many_linear x N
  have hR := LateGroupSum.linear c l n
  let width (k : ι) : {w : ℝ // WidthValid (some w)} := ⟨w k,hw k⟩
  change LatePass _ _ (fun k => (RadialForms.coefficient (2+m) (2+l) n : ℂ) •
    ∑ a, ∑ i, ∑ j, (H k).entry ϑ (w k) N a i j)
  refine LatePass.smul ?_ hP _
  refine LatePass.sum _ hP.mono hP fun a _ => LatePass.sum _ hP.mono hP fun i _ =>
    LatePass.sum _ hP.mono hP fun j _ => ?_
  have hA := (h i j).ofGroupModes hR
  have hu := (late_group_raw_pass x ϑ hB hm a i).reindex (fun _ : ι => ())
  have hv := (late_group_return_pass x ϑ hB hl a j).reindex (fun _ : ι => ())
  have hy := (late_group_column_pass x ϑ hB hm a i).1.reindex width
  have hz := (late_group_column_pass x ϑ hB hl a j).2.reindex width
  have h₁ := hz.comp (hA.comp hu hP.mono) hP.mono
  have h₂ := hv.comp (hA.comp hy hP.mono) hP.mono
  have he (k) := (H k).entry_eq ϑ (hw k) N a i j
  simp only [he,sub_eq_add_neg]
  refine LatePass.smul (h₁.add ?_ hP.mono hP) hP _
  simpa only [neg_one_smul] using h₂.smul hP (-1)

end QG.Scalar.Scattering.LateLift
