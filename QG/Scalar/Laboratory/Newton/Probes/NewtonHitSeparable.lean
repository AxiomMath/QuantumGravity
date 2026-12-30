import QG.Scalar.Laboratory.Newton.Probes.NewtonHitAlgebra
import QG.Scalar.Laboratory.Newton.Probes.NewtonHitLower
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Topology.Algebra.Module.Basic

/-! Norm separability of the finite-mode polynomial squares. -/

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Pointwise

namespace QG.Scalar.Laboratory

open ScalarModel Boson

set_option autoImplicit false
set_option synthInstance.maxSize 4096

private abbrev HitSequence := ℕ → Op completedHilbert

private theorem hit_lower_sequences :
    ∃ S : Set HitSequence, TopologicalSpace.IsSeparable S ∧
      ∀ {f : Amp} (hf : Amplitude f), (fun m => newtonHitLower m hf) ∈ S := by
  let : MeasureTheory.IsSeparable (volume : Measure Space3) := isSeparable_of_sigmaFinite _
  let : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by simp⟩
  let : SecondCountableTopology RealFrameAmbient := Lp.SecondCountableTopology
  let A := ampLp '' {f : Amp | Amplitude f}
  have hRep (w : A) : ∃ f, Amplitude f ∧ ampLp f = w.val := w.property
  choose f hf hEq using hRep
  let L (w : A) (m : ℕ) : Op completedHilbert := newtonHitLower m (hf w)
  have hCont : Continuous L := by
    apply continuous_pi
    intro m
    let c : ℝ := ∑ k ∈ Finset.range m, Real.sqrt ((k : ℝ) + 1)
    have hc : 0 ≤ c := by unfold c; positivity
    apply (LipschitzWith.of_dist_le_mul (K := ⟨c, hc⟩) (f := fun w : A => L w m) ?_).continuous
    intro x y
    change dist (newtonHitLower m (hf x)) (newtonHitLower m (hf y)) ≤ c * dist x.val y.val
    rw [← hEq x, ← hEq y]
    exact newtonHitLower_lipschitz m (hf x) (hf y)
  refine ⟨range L, isSeparable_range hCont, ?_⟩
  intro g hg
  let w : A := ⟨ampLp g, ⟨g, hg, rfl⟩⟩
  refine ⟨w, funext fun m => ?_⟩
  have h := newtonHitLower_lipschitz m (hf w) hg
  rw [hEq w, show w.val = ampLp g from rfl, dist_self, mul_zero] at h
  exact dist_le_zero.mp h

private theorem hit_word_span_separable {S : Set HitSequence} (hS : TopologicalSpace.IsSeparable S) :
    TopologicalSpace.IsSeparable (Algebra.adjoin ℂ S : Set HitSequence) := by
  change TopologicalSpace.IsSeparable
    ((Algebra.adjoin ℂ S).toSubmodule : Set HitSequence)
  rw [Algebra.adjoin_eq_span]
  apply TopologicalSpace.IsSeparable.span
  have hPow (n : ℕ) : TopologicalSpace.IsSeparable (S ^ n) := by
    induction n with
    | zero =>
      rw [pow_zero]
      change TopologicalSpace.IsSeparable ({(1 : HitSequence)} : Set HitSequence)
      exact (countable_singleton _).isSeparable
    | succ n ih =>
      rw [pow_succ, ← Set.image_mul_prod]
      exact (ih.prod hS).image (continuous_fst.mul continuous_snd)
  apply (TopologicalSpace.IsSeparable.iUnion hPow).mono
  intro A hA
  apply mem_iUnion.mpr
  induction hA using Submonoid.closure_induction with
  | mem A hA => exact ⟨1, by simpa only [pow_one] using hA⟩
  | one => exact ⟨0, by simp⟩
  | mul A B _ _ hA hB =>
    obtain ⟨n, hn⟩ := hA
    obtain ⟨m, hm⟩ := hB
    exact ⟨n + m, by rw [pow_add]; exact Set.mul_mem_mul hn hm⟩

private theorem hit_algebra_separable (V : Set Space3) :
    TopologicalSpace.IsSeparable (newtonHitAlgebra V : Set HitSequence) := by
  obtain ⟨S, hS, hLower⟩ := hit_lower_sequences
  let adj (A : HitSequence) : HitSequence := fun m => (A m).adjoint
  have hAdj : Continuous adj := by
    apply continuous_pi
    intro m
    exact ContinuousLinearMap.adjoint.continuous.comp (continuous_apply m)
  refine (hit_word_span_separable (hS.union (hS.image hAdj))).mono ?_
  apply Algebra.adjoin_mono
  rintro A ⟨f, hf, _, rfl | rfl⟩
  · exact Or.inl (hLower hf)
  · exact Or.inr ⟨_, hLower hf, rfl⟩

set_option maxHeartbeats 1000000 in
/-- The operator-norm closure of the finite-mode polynomial squares is separable
for each momentum set and input count. -/
theorem newton_hit_space_separable (V : Set Space3) (n : ℕ) :
    TopologicalSpace.IsSeparable (newtonHitSpace V n : Set (Op completedHilbert)) := by
  let compress (m : ℕ) (A : HitSequence) := newtonHitQ n * A m * newtonHitQ n
  have hCompress (m : ℕ) : Continuous (compress m) :=
    (continuous_const.mul (continuous_apply m)).mul continuous_const
  have hSep : TopologicalSpace.IsSeparable
      (⋃ m : ℕ, compress m '' (newtonHitAlgebra V : Set HitSequence)) :=
    TopologicalSpace.IsSeparable.iUnion fun m => (hit_algebra_separable V).image (hCompress m)
  change TopologicalSpace.IsSeparable (closure (newtonHitForms V n : Set (Op completedHilbert)))
  apply TopologicalSpace.IsSeparable.closure
  apply hSep.mono
  rintro X ⟨A, hA, hX⟩
  obtain ⟨m, hm⟩ := hX.exists
  exact mem_iUnion.mpr ⟨m, A, hA, hm⟩

end QG.Scalar.Laboratory
