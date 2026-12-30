import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialAnnularProjections
import Mathlib.Analysis.Normed.Group.Tannery

/-! Norm convergence and strong limits of count-shifting Wick rows,
with a square-summable physical input budget. -/

noncomputable section
open Filter
open scoped InnerProductSpace Topology

namespace QG.Scalar.Scattering
open ScalarModel
open private fixedSubspace mem_fixedSubspace fixedSubspaces_orthogonal from
  QG.Scalar.Scattering.Delay.DelayOrthogonalPieces

variable {H : Hilbert} {hbar : ℝ} (F : Fock H hbar)
variable {V : Set Space3} (hV : MeasurableSet V) (o i : ℕ)

private theorem countShift_hasSum {A : (ℕ × ℕ) → H.E}
    (hA : ∀ z, trialAnnularProjection F hV (z.1+o) z.2 (A z) = A z)
    (hS : Summable fun z => ‖A z‖ ^ 2) :
    HasSum A (∑' z, A z) ∧ ‖∑' z, A z‖ ^ 2 = ∑' z, ‖A z‖ ^ 2 := by
  let Q (z : ℕ × ℕ) := trialAnnularProjection F hV (z.1+o) z.2
  let u (z : ℕ × ℕ) : fixedSubspace (Q z) := ⟨A z, (mem_fixedSubspace (Q z) _).mpr (hA z)⟩
  have hF := fixedSubspaces_orthogonal Q
    (fun z => (trialAnnularProjection_selfAdjoint F hV (z.1+o) z.2).adjoint_eq)
    (fun a b h => trialAnnularProjection_disjoint F hV (i := (a.1+o,a.2)) (j := (b.1+o,b.2))
      (fun h' => by
        have h₁ : a.1+o = b.1+o := congrArg Prod.fst h'
        have h₂ := congrArg Prod.snd h'
        exact h (Prod.ext (Nat.add_right_cancel h₁) h₂)))
  have hs : Summable A := (hF.summable_iff_norm_sq_summable u).mpr hS
  exact ⟨hs.hasSum, tendsto_nhds_unique_of_forall (hs.hasSum.norm.pow 2) hS.hasSum
    (fun D => hF.norm_sum u D)⟩

variable (A : (ℕ × ℕ) → Op H) {D : ℝ} (hD : 0 ≤ D)
variable (hA : ∀ z v, trialAnnularProjection F hV (z.1+o) z.2 (A z v) = A z v)
variable (hBound : ∀ z v, ‖A z v‖ ^ 2 ≤ D^2 * ‖trialAnnularProjection F hV (z.1+i) z.2 v‖ ^ 2)

include hBound in
private theorem trialCountShiftSq_summable (v : H.E) :
    Summable fun z => ‖A z v‖ ^ 2 :=
  Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun z => hBound z v)
    ((trialAnnularProjection_sq_summable F hV i v).mul_left (D^2))

include hBound in
theorem trialCountShift_inputProjection (z : ℕ × ℕ) (v : H.E) :
    A z (trialAnnularProjection F hV (z.1+i) z.2 v) = A z v := by
  let Q := trialAnnularProjection F hV (z.1+i) z.2
  have hQ : Q (v - Q v) = 0 := by
    rw [map_sub, trialAnnularProjection_idempotent F hV (z.1+i) z.2 v, sub_self]
  have h := hBound z (v - Q v)
  change ‖A z (v - Q v)‖ ^ 2 ≤ D^2 * ‖Q (v - Q v)‖ ^ 2 at h
  have hZero : ‖A z (v - Q v)‖ ^ 2 = 0 := by
    rw [hQ, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero] at h
    exact le_antisymm h (sq_nonneg _)
  have hz : A z (v - Q v) = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hZero)
  rw [map_sub, sub_eq_zero] at hz
  exact hz.symm

private def trialCountShiftLinear : H.E →ₗ[ℂ] H.E where
  toFun v := ∑' z, A z v
  map_add' u v := by
    simp only [map_add]
    exact (countShift_hasSum F hV o (fun z => hA z u)
      (trialCountShiftSq_summable F hV i A hBound u)).1.summable.tsum_add
      (countShift_hasSum F hV o (fun z => hA z v)
        (trialCountShiftSq_summable F hV i A hBound v)).1.summable
  map_smul' a v := by
    simp only [map_smul, RingHom.id_apply]
    exact (countShift_hasSum F hV o (fun z => hA z v)
      (trialCountShiftSq_summable F hV i A hBound v)).1.summable.tsum_const_smul a

include hD in
private theorem trialCountShiftLinear_bound (v : H.E) :
    ‖trialCountShiftLinear F hV o i A hA hBound v‖ ≤ D * ‖v‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hD (norm_nonneg _))).mp
  change ‖∑' z, A z v‖ ^ 2 ≤ (D * ‖v‖)^2
  rw [(countShift_hasSum F hV o (fun z => hA z v)
    (trialCountShiftSq_summable F hV i A hBound v)).2, mul_pow]
  refine ((trialCountShiftSq_summable F hV i A hBound v).tsum_le_tsum
    (fun z => hBound z v) ((trialAnnularProjection_sq_summable F hV i v).mul_left (D^2))).trans ?_
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left (trialAnnularProjection_sq_tsum_le F hV i v) (sq_nonneg D)

/-- The normal-ordered count shift, summed in the original Fock space. -/
def trialCountShiftSum : Op H :=
  (trialCountShiftLinear F hV o i A hA hBound).mkContinuous D
    (trialCountShiftLinear_bound F hV o i A hD hA hBound)

theorem trialCountShiftSum_norm_le : ‖trialCountShiftSum F hV o i A hD hA hBound‖ ≤ D :=
  LinearMap.mkContinuous_norm_le _ hD _

theorem trialCountShiftSum_hasSum (v : H.E) :
    HasSum (fun z => A z v) (trialCountShiftSum F hV o i A hD hA hBound v) ∧
    ‖trialCountShiftSum F hV o i A hD hA hBound v‖ ^ 2 = ∑' z, ‖A z v‖ ^ 2 :=
  countShift_hasSum F hV o (fun z => hA z v) (trialCountShiftSq_summable F hV i A hBound v)

/-- Reading one exact physical output count recovers its individual
Wick row from the completed sum. -/
theorem trialCountShiftSum_projection (z : ℕ × ℕ) (v : H.E) :
    trialAnnularProjection F hV (z.1+o) z.2 (trialCountShiftSum F hV o i A hD hA hBound v) = A z v := by
  let Q := trialAnnularProjection F hV (z.1+o) z.2
  have hSum := Q.hasSum (trialCountShiftSum_hasSum F hV o i A hD hA hBound v).1
  have hOne : HasSum (fun w : ℕ × ℕ => if w = z then A z v else 0) (A z v) := hasSum_ite_eq z _
  classical
  refine hSum.unique (hOne.congr_fun fun w => ?_)
  by_cases hw : w = z
  · subst w
    exact (hA z v).trans (by simp)
  · rw [ite_eq_right hw, ← hA w v]
    apply trialAnnularProjection_disjoint F hV
      (i := (z.1+o,z.2)) (j := (w.1+o,w.2))
    intro he
    have h₁ := congrArg Prod.fst he
    have h₂ := congrArg Prod.snd he
    exact hw ((Prod.ext (Nat.add_right_cancel h₁) h₂).symm)

/-- A bounded operator commuting with each physical count row commutes
with the closed count sum. -/
theorem trialCountShiftSum_commutes (T : Op H) (hT : ∀ z, Commute T (A z)) :
    Commute T (trialCountShiftSum F hV o i A hD hA hBound) := by
  apply ContinuousLinearMap.ext
  intro v
  change T (trialCountShiftSum F hV o i A hD hA hBound v) =
    trialCountShiftSum F hV o i A hD hA hBound (T v)
  refine (T.hasSum (trialCountShiftSum_hasSum F hV o i A hD hA hBound v).1).unique
    ((trialCountShiftSum_hasSum F hV o i A hD hA hBound (T v)).1.congr_fun fun z => ?_)
  exact DFunLike.congr_fun (hT z).eq v

/-- Matching reverse slices assemble to the adjoint on the full Fock
space. The reverse slices retain the complete output occupation. -/
theorem trialCountShiftSum_adjoint (A' : (ℕ × ℕ) → Op H) {D' : ℝ} (hD' : 0 ≤ D')
    (hA' : ∀ z v, trialAnnularProjection F hV (z.1+i) z.2 (A' z v) = A' z v)
    (hBound' : ∀ z v, ‖A' z v‖ ^ 2 ≤ D'^2 * ‖trialAnnularProjection F hV (z.1+o) z.2 v‖ ^ 2)
    (hAdj : ∀ z, (A z).adjoint = A' z) :
    (trialCountShiftSum F hV o i A hD hA hBound).adjoint =
      trialCountShiftSum F hV i o A' hD' hA' hBound' := by
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_left ℂ
  intro u
  rw [ContinuousLinearMap.adjoint_inner_right]
  have hLeft := ((trialCountShiftSum_hasSum F hV o i A hD hA hBound u).1.inner (𝕜 := ℂ)
    (tendsto_const_nhds (x := v)))
  have hRight := (tendsto_const_nhds (x := u)).inner (𝕜 := ℂ)
    (trialCountShiftSum_hasSum F hV i o A' hD' hA' hBound' v).1
  apply tendsto_nhds_unique_of_forall hLeft hRight
  intro L
  rw [sum_inner, inner_sum]
  apply Finset.sum_congr rfl
  intro z _
  rw [← hAdj z, ContinuousLinearMap.adjoint_inner_right]

/-- Strong zero limits of fixed count slices pass to their sum under
the uniform square bound by the physical input count distribution. -/
theorem trialCountShiftSum_tendsto {α : Type*} {l : Filter α}
    (T : α → (ℕ × ℕ) → Op H)
    (hT : ∀ t z v, trialAnnularProjection F hV (z.1+o) z.2 (T t z v) = T t z v)
    (hTBound : ∀ t z v, ‖T t z v‖ ^ 2 ≤ D^2 * ‖trialAnnularProjection F hV (z.1+i) z.2 v‖ ^ 2) (v : H.E)
    (hlim : ∀ z, Tendsto (fun t => T t z v) l (𝓝 0)) :
    Tendsto (fun t => trialCountShiftSum F hV o i (T t) hD (hT t) (hTBound t) v) l (𝓝 0) := by
  have hsq (z : ℕ × ℕ) : Tendsto (fun t => ‖T t z v‖ ^ 2) l (𝓝 (0 : ℝ)) := by
    simpa only [norm_zero, zero_pow (by decide : 2 ≠ 0)] using (hlim z).norm.pow 2
  have hSum := tendsto_tsum_of_dominated_convergence
    ((trialAnnularProjection_sq_summable F hV i v).mul_left (D^2)) hsq
    (Eventually.of_forall fun t z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact hTBound t z v)
  simp only [tsum_zero] at hSum
  have hNorm := hSum.congr fun t =>
    (trialCountShiftSum_hasSum F hV o i (T t) hD (hT t) (hTBound t) v).2.symm
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hNorm.sqrt

end QG.Scalar.Scattering
