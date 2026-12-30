import QG.Scalar.Laboratory.Newton.Probes.NewtonHitAdjoint
import QG.Scalar.Laboratory.Newton.Probes.NewtonHitLeibniz
import QG.Scalar.Laboratory.Newton.Probes.NewtonHitProducts
import QG.Scalar.Laboratory.Newton.Probes.NewtonHitRotation

/-! The finite-mode approximation on arbitrary bounded count squares
reduces to a single contraction with a one-particle annihilator. -/

noncomputable section

open Set Filter MeasureTheory

namespace QG.Scalar.Laboratory

open ScalarModel Boson
open private hit_bracket_continuous from QG.Scalar.Laboratory.Newton.Probes.NewtonHitRotation

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

variable {c : Constants} (D : NewtonLocalGroup c) (V : Set Space3)

/-- The one-letter commutator test, uniform in neither the number
cut nor the selected mode. Both are fixed before approximation. -/
def NewtonHitContractions : Prop :=
  ∀ n : ℕ, ∀ {f : Amp} (hf : Amplitude f), (∀ᵐ k ∂volume, k ∉ V → f k = 0) →
    newtonHitBracket D n (newtonHitLower (n+1) hf) ∈ newtonHitSpace V n

variable {D V}

private theorem hit_contraction_lower (h : NewtonHitContractions D V)
    (n : ℕ) {f : Amp} (hf : Amplitude f) (hV : ∀ᵐ k ∂volume, k ∉ V → f k = 0) :
    ∀ᶠ m in atTop, newtonHitBracket D n (newtonHitLower m hf) ∈ newtonHitSpace V n := by
  filter_upwards [eventually_ge_atTop (n+1)] with m hm
  have he : newtonHitBracket D n (newtonHitLower m hf) =
      newtonHitBracket D n (newtonHitLower (n+1) hf) := by
    rw [← newtonHitBracket_square D n (newtonHitLower m hf),
      ← newtonHitBracket_square D n (newtonHitLower (n+1) hf)]
    rw [mul_assoc,mul_assoc (newtonHitQ (n+1)) (newtonHitLower (n+1) hf),
      newtonHitLower_right hm,newtonHitLower_right le_rfl]
  rw [he]
  exact h n hf hV

private theorem hit_contraction_poly (h : NewtonHitContractions D V)
    {A : ℕ → Op completedHilbert} (hA : A ∈ newtonHitAlgebra V) :
    ∀ n, ∀ᶠ m in atTop, newtonHitBracket D n (A m) ∈ newtonHitSpace V n := by
  unfold newtonHitAlgebra at hA
  induction hA using Algebra.adjoin_induction with
  | mem A hA =>
    obtain ⟨_,hf,hV,rfl|rfl⟩ := hA
    · exact fun n => hit_contraction_lower h n hf hV
    intro n
    filter_upwards [hit_contraction_lower h n hf hV] with m hm
    rw [newtonHitBracket_adjoint]
    exact (newtonHitSpace V n).neg_mem (newtonHitSpace_adjoint hm)
  | algebraMap z =>
    intro n
    refine Eventually.of_forall fun m => ?_
    rw [Algebra.algebraMap_eq_smul_one,Pi.smul_apply,Pi.one_apply]
    have he : newtonHitBracket D n (z • 1) = z • newtonHitBracket D n 1 := by
      simp only [newtonHitBracket,mul_smul_comm,smul_mul_assoc,smul_sub]
    rw [he,newtonHitBracket_one,smul_zero]
    exact (newtonHitSpace V n).zero_mem
  | add A B _ _ ha hb =>
    intro n
    filter_upwards [ha n,hb n] with m h₁ h₂
    have he : newtonHitBracket D n (A m + B m) =
        newtonHitBracket D n (A m) + newtonHitBracket D n (B m) := by
      simp only [newtonHitBracket,mul_add,add_mul]
      abel
    rw [Pi.add_apply,he]
    exact (newtonHitSpace V n).add_mem h₁ h₂
  | mul A B hA hB ha hb =>
    intro n
    obtain ⟨k,hk,sa,sb,pa,pb⟩ :=
      ((eventually_ge_atTop n).and ((newtonHitAlgebra_sides hA n).and
        ((newtonHitAlgebra_sides hB n).and ((newtonHitAlgebra_products hA n).and
          (newtonHitAlgebra_products hB n))))).exists
    filter_upwards [ha k,hb k,sa,sb,pa,pb] with m h₁ h₂ a b p q
    rw [Pi.mul_apply,newtonHitBracket_leibniz D hk _ _ a.2 b.1]
    exact (newtonHitSpace V n).add_mem (q _ h₁).2 (p _ h₂).1

/-- Both sides of the approximating square can be enlarged by exactly
one occupation before taking a further generator commutator. -/
theorem NewtonHitContractions.bracket (h : NewtonHitContractions D V)
    (n : ℕ) (X : Op completedHilbert) (hX : X ∈ newtonHitSpace V (n+1)) :
    newtonHitBracket D n X ∈ newtonHitSpace V n := by
  refine newtonHitSpace_map _ (hit_bracket_continuous D n) ?_ hX
  rintro Y ⟨A,hA,hY⟩
  obtain ⟨m,hm,h'⟩ := (hY.and (hit_contraction_poly h hA n)).exists
  rw [← hm,newtonHitBracket_square]
  exact h'

/-- The full group and one further commutator on each bounded square. -/
theorem NewtonHitContractions.rotate (h : NewtonHitContractions D V)
    {A : Op completedHilbert} (hA : ∀ n, newtonHitQ n * A * newtonHitQ n ∈ newtonHitSpace V n) :
    ∀ n t, let P := newtonHitConjugate D A t
      newtonHitQ n * P * newtonHitQ n ∈ newtonHitSpace V n ∧
        newtonHitBracket D n P ∈ newtonHitSpace V n :=
  newton_hit_rotation D A (newtonHitSpace V) (newtonHitSpace_closed V) hA h.bracket

end QG.Scalar.Laboratory
