import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialAnnularProjections
import Mathlib.Analysis.Normed.Group.Tannery

/-! Orthogonal assembly of collision rows that change both the selected
soft occupation and the number of legs in its complement. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Scattering
open private fixedSubspace mem_fixedSubspace fixedSubspaces_orthogonal from
  QG.Scalar.Scattering.Delay.DelayOrthogonalPieces

variable {H : Hilbert} {h₀ : ℝ} (F : Fock H h₀) {V : Set Space3} (hV : MeasurableSet V)

private def collisionShift (p q : ℕ) (z : ℕ × ℕ) : ℕ × ℕ := (z.1+p,z.2+q)

private theorem collisionShift_injective (p q : ℕ) : Function.Injective (collisionShift p q) := by
  intro a b h
  exact Prod.ext (Nat.add_right_cancel (congrArg Prod.fst h)) (Nat.add_right_cancel (congrArg Prod.snd h))

private def collisionCountProjection (p q : ℕ) (z : ℕ × ℕ) : Op H :=
  trialAnnularProjection F hV (z.1+p) (z.2+q)

private theorem collisionCountProjection_disjoint (p q : ℕ) {z₁ z₂ : ℕ × ℕ}
    (h : z₁ ≠ z₂) (v : H.E) :
    collisionCountProjection F hV p q z₁ (collisionCountProjection F hV p q z₂ v) = 0 :=
  trialAnnularProjection_disjoint F hV (i := collisionShift p q z₁) (j := collisionShift p q z₂)
    (fun e => h (collisionShift_injective p q e)) v

private theorem collisionCountProjection_squares (p q : ℕ) (v : H.E) :
    Summable (fun z => ‖collisionCountProjection F hV p q z v‖^2) ∧
      (∑' z, ‖collisionCountProjection F hV p q z v‖^2) ≤ ‖v‖^2 := by
  let f := fun z : ℕ × ℕ => ‖trialAnnularProjection F hV (z.1+p) z.2 v‖^2
  let g := collisionShift 0 q
  have hf : Summable f := trialAnnularProjection_sq_summable F hV p v
  have hg : Function.Injective g := collisionShift_injective 0 q
  have he : f ∘ g = (fun z => ‖collisionCountProjection F hV p q z v‖^2) := by
    funext z
    simp only [Function.comp_apply, f, g, collisionShift, add_zero, collisionCountProjection]
  rw [← he]
  have hs : Summable (f ∘ g) := hf.comp_injective hg
  have hle : (∑' z, (f ∘ g) z) ≤ ∑' z, f z :=
    hs.tsum_le_tsum_of_inj g hg (fun z _ => sq_nonneg _) (fun _ => le_rfl) hf
  exact ⟨hs,hle.trans (trialAnnularProjection_sq_tsum_le F hV p v)⟩

private theorem collisionCountProjection_hasSum (p q : ℕ) (u : (ℕ × ℕ) → H.E)
    (hu : ∀ z, trialAnnularProjection F hV (z.1+p) (z.2+q) (u z) = u z)
    (hs : Summable fun z => ‖u z‖^2) :
    HasSum u (∑' z, u z) ∧ ‖∑' z, u z‖^2 = ∑' z, ‖u z‖^2 := by
  let P := collisionCountProjection F hV p q
  let w (z : ℕ × ℕ) : fixedSubspace (P z) := ⟨u z, (mem_fixedSubspace _ _).mpr (hu z)⟩
  have hF := fixedSubspaces_orthogonal P
    (fun z => (trialAnnularProjection_selfAdjoint F hV (z.1+p) (z.2+q)).adjoint_eq)
    (fun _ _ h => collisionCountProjection_disjoint F hV p q h)
  have hU : Summable u := (hF.summable_iff_norm_sq_summable w).mpr hs
  exact ⟨hU.hasSum, tendsto_nhds_unique_of_forall (hU.hasSum.norm.pow 2) hs.hasSum
    (fun D => hF.norm_sum w D)⟩

variable (o i b a : ℕ) (A : (ℕ × ℕ) → Op H) {D : ℝ}
variable (hOut : ∀ z v, trialAnnularProjection F hV (z.1+o) (z.2+b) (A z v) = A z v)
variable (hBound : ∀ z v,
  ‖A z v‖^2 ≤ D^2 * ‖trialAnnularProjection F hV (z.1+i) (z.2+a) v‖^2)

include hBound in
private theorem collisionCountSum_squares (v : H.E) : Summable (fun z => ‖A z v‖^2) :=
  Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun z => hBound z v)
    ((collisionCountProjection_squares F hV i a v).1.mul_left (D^2))

include hOut hBound in
private theorem collisionCountSum_hasSum' (v : H.E) :
    HasSum (fun z => A z v) (∑' z, A z v) ∧ ‖∑' z, A z v‖^2 = ∑' z, ‖A z v‖^2 :=
  collisionCountProjection_hasSum F hV o b _ (fun z => hOut z v)
    (collisionCountSum_squares F hV i a A hBound v)

private def collisionCountSum_linear : H.E →ₗ[ℂ] H.E where
  toFun v := ∑' z, A z v
  map_add' v w := by
    simp only [map_add]
    exact ((collisionCountSum_hasSum' F hV o i b a A hOut hBound v).1.summable).tsum_add
      (collisionCountSum_hasSum' F hV o i b a A hOut hBound w).1.summable
  map_smul' k v := by
    simp only [map_smul, RingHom.id_apply]
    exact (collisionCountSum_hasSum' F hV o i b a A hOut hBound v).1.summable.tsum_const_smul k

/-- The collision sum has separate shifts of the soft annular count and
its complement count, and one norm bound for all unchanged occupations. -/
def movingOrderedWait_collisionCountSum (hD : 0 ≤ D) : Op H :=
  (collisionCountSum_linear F hV o i b a A hOut hBound).mkContinuous D fun v => by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hD (norm_nonneg _))).mp
    change ‖∑' z, A z v‖^2 ≤ (D * ‖v‖)^2
    rw [(collisionCountSum_hasSum' F hV o i b a A hOut hBound v).2,mul_pow]
    have h := (collisionCountProjection_squares F hV i a v)
    refine ((collisionCountSum_squares F hV i a A hBound v).tsum_le_tsum
      (fun z => hBound z v) (h.1.mul_left (D^2))).trans ?_
    rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left h.2 (sq_nonneg _)

theorem movingOrderedWait_collisionCountSum_norm (hD : 0 ≤ D) :
    ‖movingOrderedWait_collisionCountSum F hV o i b a A hOut hBound hD‖ ≤ D :=
  LinearMap.mkContinuous_norm_le _ hD _

theorem movingOrderedWait_collisionCountSum_hasSum (hD : 0 ≤ D) (v : H.E) :
    HasSum (fun z => A z v) (movingOrderedWait_collisionCountSum F hV o i b a A hOut hBound hD v) :=
  (collisionCountSum_hasSum' F hV o i b a A hOut hBound v).1

/-- Reversing the measured rows reverses both occupation shifts of the
whole collision operator. -/
theorem movingOrderedWait_collisionCountSum_adjoint (hD : 0 ≤ D)
    (A' : (ℕ × ℕ) → Op H) {D' : ℝ} (hD' : 0 ≤ D')
    (hOut' : ∀ z v, trialAnnularProjection F hV (z.1+i) (z.2+a) (A' z v) = A' z v)
    (hBound' : ∀ z v, ‖A' z v‖^2 ≤ D'^2 * ‖trialAnnularProjection F hV (z.1+o) (z.2+b) v‖^2)
    (hAdj : ∀ z, (A z).adjoint = A' z) :
    (movingOrderedWait_collisionCountSum F hV o i b a A hOut hBound hD).adjoint =
      movingOrderedWait_collisionCountSum F hV i o a b A' hOut' hBound' hD' := by
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_left ℂ
  intro u
  rw [ContinuousLinearMap.adjoint_inner_right]
  have h₁ := (movingOrderedWait_collisionCountSum_hasSum F hV o i b a A hOut hBound hD u).inner
    (𝕜 := ℂ) (tendsto_const_nhds (x := v))
  have h₂ := (tendsto_const_nhds (x := u)).inner (𝕜 := ℂ)
    (movingOrderedWait_collisionCountSum_hasSum F hV i o a b A' hOut' hBound' hD' v)
  apply tendsto_nhds_unique_of_forall h₁ h₂
  intro s
  rw [sum_inner, inner_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [← hAdj z, ContinuousLinearMap.adjoint_inner_right]


/-- Strong convergence of the physical rows passes to the full
two-count sum under one square-summable input budget. -/
theorem movingOrderedWait_collisionCountSum_tendsto {α : Type*} {L : Filter α}
    (hD : 0 ≤ D) (T : α → (ℕ × ℕ) → Op H)
    (hT : ∀ t z v, trialAnnularProjection F hV (z.1+o) (z.2+b) (T t z v) = T t z v)
    (hPrice : ∀ t z v, ‖T t z v‖^2 ≤
      D^2 * ‖trialAnnularProjection F hV (z.1+i) (z.2+a) v‖^2)
    (v : H.E) (hLim : ∀ z, Tendsto (fun t => T t z v) L (𝓝 0)) :
    Tendsto (fun t => movingOrderedWait_collisionCountSum F hV o i b a (T t) (hT t) (hPrice t) hD v)
      L (𝓝 0) := by
  have hSq (z : ℕ × ℕ) : Tendsto (fun t => ‖T t z v‖^2) L (𝓝 (0 : ℝ)) := by
    simpa only [norm_zero, zero_pow (by decide : 2 ≠ 0)] using (hLim z).norm.pow 2
  have hSum := tendsto_tsum_of_dominated_convergence
    ((collisionCountProjection_squares F hV i a v).1.mul_left (D^2)) hSq
    (Eventually.of_forall fun t z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact hPrice t z v)
  simp only [tsum_zero] at hSum
  have hNorm := hSum.congr fun t =>
    (collisionCountSum_hasSum' F hV o i b a (T t) (hT t) (hPrice t) v).2.symm
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have h₀ : Tendsto (fun t => ‖∑' z, T t z v‖) L (𝓝 0) := by
    simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hNorm.sqrt
  exact h₀.congr fun t => congrArg norm
    (movingOrderedWait_collisionCountSum_hasSum F hV o i b a (T t) (hT t) (hPrice t) hD v).tsum_eq


end QG.Scalar.Fields
