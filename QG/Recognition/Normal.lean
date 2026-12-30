import QG.Recognition.Readings
import QG.Recognition.Spectral

/-! Concrete normal operations for a binary projective measurement or
a single isometry. The two outputs share the original trace budget. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace Topology ENNReal ComplexConjugate
namespace QG.Recognition
open ScalarModel

open scoped ComplexOrder

variable {H K : Hilbert}

theorem readAdd (ρ : Density H.E) (T W : Op H) : ρ.read (T + W) = ρ.read T + ρ.read W := by
  simpa only [Density.read, add_apply, inner_add_right] using
    ((readSum ρ T).add (readSum ρ W)).tsum_eq

def sandwich (V : Between H K) : Op K →L[ℂ] Op H :=
  (V.adjoint.postcomp H.E).comp (V.precomp K.E)

theorem sandwichEntry (V : Between H K) (T : Op K) (x y : H.E) :
    ⟪x, sandwich V T y⟫_ℂ = ⟪V x, T (V y)⟫_ℂ :=
  ContinuousLinearMap.adjoint_inner_right V x (T (V y))

theorem sandwichZero (T : Op K) : sandwich (0 : Between H K) T = 0 := by
  refine operatorDiag fun v => ?_
  rw [sandwichEntry]
  simp

theorem sandwichSum (ρ : Density H.E) (V : Between H K) (T : Op K) :
    HasSum (fun n => ⟪V (ρ.vec n), T (V (ρ.vec n))⟫_ℂ) (ρ.read (sandwich V T)) := by
  simp_rw [← sandwichEntry]
  exact readSum ρ _

theorem sumCP (V W : Between H K) (n : ℕ) (T : Fin n → Fin n → Op K)
    (ht : MatrixPositive T) :
    MatrixPositive (fun i j => (sandwich V + sandwich W) (T i j)) := by
  intro v
  simp only [add_apply, inner_add_right, sandwichEntry, Finset.sum_add_distrib]
  exact add_nonneg (ht (V ∘ v)) (ht (W ∘ v))

theorem sumUnital {V W : Between H K} (h : ∀ x, ‖V x‖ ^ 2 + ‖W x‖ ^ 2 = ‖x‖ ^ 2) :
    (sandwich V + sandwich W) 1 = 1 := by
  refine operatorDiag fun v => ?_
  simp only [add_apply, inner_add_right, sandwichEntry, one_apply_eq_self,
    inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
    ← Complex.ofReal_add, h]

theorem sumNormal {V W : Between H K} (h : ∀ x, ‖V x‖ ^ 2 + ‖W x‖ ^ 2 ≤ ‖x‖ ^ 2)
    (ρ : Density H.E) :
    ∃ v : ℕ → K.E, Summable (fun n => ‖v n‖ ^ 2) ∧ (∑' n, ‖v n‖ ^ 2) ≤ 1 ∧
      ∀ T, ρ.read ((sandwich V + sandwich W) T) = ∑' n, ⟪v n, T (v n)⟫_ℂ := by
  let p : ℕ ≃ ℕ ⊕ ℕ := (Denumerable.eqv _).symm
  let v : ℕ ⊕ ℕ → K.E := Sum.elim (V ∘ ρ.vec) (W ∘ ρ.vec)
  have hv := Summable.of_nonneg_of_le (g := fun n => ‖V (ρ.vec n)‖ ^ 2) (fun _ => sq_nonneg _)
    (fun n => (le_add_of_nonneg_right (sq_nonneg _)).trans (h (ρ.vec n))) ρ.trace_one.summable
  have hw := Summable.of_nonneg_of_le (g := fun n => ‖W (ρ.vec n)‖ ^ 2) (fun _ => sq_nonneg _)
    (fun n => (le_add_of_nonneg_left (sq_nonneg _)).trans (h (ρ.vec n))) ρ.trace_one.summable
  have hs := (p.hasSum_iff (f := fun n => ‖v n‖ ^ 2)).mpr (HasSum.sum hv.hasSum hw.hasSum)
  refine ⟨v ∘ p, hs.summable, hs.tsum_eq.trans_le ?_, fun T => ?_⟩
  · exact hasSum_le (fun n => h (ρ.vec n)) (hv.hasSum.add hw.hasSum) ρ.trace_one
  rw [add_apply, readAdd]
  exact ((p.hasSum_iff (f := fun n => ⟪v n, T (v n)⟫_ℂ)).mpr
    (HasSum.sum (sandwichSum ρ V T) (sandwichSum ρ W T))).tsum_eq.symm

def twoBranch (V W : Between H K) (h : ∀ x, ‖V x‖ ^ 2 + ‖W x‖ ^ 2 ≤ ‖x‖ ^ 2) :
    Operation H K where
  pull := sandwich V + sandwich W
  cp := sumCP V W
  normal := sumNormal h

end QG.Recognition
