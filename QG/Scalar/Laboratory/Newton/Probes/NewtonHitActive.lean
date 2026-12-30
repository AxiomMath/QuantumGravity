import QG.Scalar.Laboratory.Newton.Probes.NewtonHitContractions
import QG.Scalar.Laboratory.Newton.Probes.NewtonHitWeak

/-! The weak limit of the count squares has the same commutator
as a finite prefix. The shells beyond that prefix vanish in the
commutator separately, so no assertion of norm convergence of the
full unwindowed prefix is needed. -/

noncomputable section

open Filter Set MeasureTheory
open scoped InnerProductSpace Topology

namespace QG.Scalar.Laboratory

open ScalarModel Fields Boson
open private hit_letter_inner from QG.Scalar.Laboratory.Newton.Probes.NewtonHitWeak

set_option autoImplicit false
set_option synthInstance.maxSize 4096

theorem newtonHitLetter_sum {ι : Type*} (S : Finset ι) (A : ι → Op completedHilbert)
    (n : ℕ) {f : Amp} (hf : Amplitude f) :
    newtonHitLetter n hf (∑ j ∈ S, A j) = ∑ j ∈ S, newtonHitLetter n hf (A j) := by
  simp only [newtonHitLetter,Finset.mul_sum,Finset.sum_mul,mul_sub,sub_mul,Finset.sum_sub_distrib]

/-- A reached shell is charged before the cutoff m. A disjoint
shell has zero commutator with the chosen lowering, exactly. -/
theorem newton_hit_active {V : Set Space3} {d n m : ℕ} {i : Fin 2}
    (A : ℕ → Op completedHilbert)
    (hA : ∀ j, Nat.sqrt (d+j) % 2 = i.val →
      (j < m ∧ NewtonHitContact V n (newtonHitSpace V n) (A j)) ∨ NewtonHitContact V n ⊥ (A j))
    (Y : Op completedHilbert)
    (hY : ∀ x y : completedHilbert.E,
      Tendsto (fun k => ⟪x,(∑ j ∈ wickVertexDyadic_colourBlockPrefix d i k, A j) y⟫_ℂ)
        atTop (𝓝 ⟪x,Y y⟫_ℂ)) :
    NewtonHitContact V n (newtonHitSpace V n) Y := by
  intro f hf hV
  let S := wickVertexDyadic_colourBlockPrefix d i
  let X (k : ℕ) := ∑ j ∈ S k, A j
  let b := d+m
  have hFinite : newtonHitLetter n hf (X b) ∈ newtonHitSpace V n := by
    unfold X
    rw [newtonHitLetter_sum]
    refine Submodule.sum_mem _ fun j hj => ?_
    rcases hA j (wickVertexDyadic_mem_colourBlockPrefix.mp hj).2 with ⟨_,h⟩|h
    · exact h hf hV
    · exact (bot_le : (⊥ : Submodule ℂ (Op completedHilbert)) ≤ newtonHitSpace V n) (h hf hV)
  have hStable : ∀ᶠ k : ℕ in atTop, newtonHitLetter n hf (X b) = newtonHitLetter n hf (X k) := by
    filter_upwards [eventually_ge_atTop b] with k hk
    unfold X
    rw [newtonHitLetter_sum,newtonHitLetter_sum]
    apply Finset.sum_subset
    · intro j hj
      obtain ⟨hj',h⟩ := wickVertexDyadic_mem_colourBlockPrefix.mp hj
      exact wickVertexDyadic_mem_colourBlockPrefix.mpr ⟨hj'.trans_le hk,h⟩
    intro j hj hj'
    have hi := (wickVertexDyadic_mem_colourBlockPrefix.mp hj).2
    rcases hA j hi with ⟨hlt,_⟩|h
    · exact (hj' (wickVertexDyadic_mem_colourBlockPrefix.mpr
        ⟨(Nat.sqrt_le_self _).trans_lt (Nat.add_lt_add_left hlt d),hi⟩)).elim
    exact (Submodule.mem_bot ℂ).mp (h hf hV)
  suffices newtonHitLetter n hf (X b) = newtonHitLetter n hf Y by rwa [← this]
  ext y
  refine ext_inner_left ℂ fun x => ?_
  have hlim : Tendsto (fun k => ⟪x,newtonHitLetter n hf (X k) y⟫_ℂ) atTop
      (𝓝 ⟪x,newtonHitLetter n hf Y y⟫_ℂ) := by
    simp only [hit_letter_inner]
    exact (hY _ _).sub (hY _ _)
  exact tendsto_nhds_unique (tendsto_const_nhds.congr'
    (hStable.mono fun _ hk => congrArg (fun T : Op completedHilbert => ⟪x,T y⟫_ℂ) hk)) hlim

/-- The sign change from the annihilator test to the generator
bracket uses the actual self-adjoint compression. -/
theorem newton_hit_contractions_of_contact {c : Constants} {V : Set Space3}
    (D : NewtonLocalGroup c)
    (h : ∀ n, NewtonHitContact V n (newtonHitSpace V n) (newtonHitK D (n+1))) :
    NewtonHitContractions D V := by
  intro n f hf hV
  rw [newtonHitBracket_eq D (Nat.lt_succ_self n)]
  have he := (newtonHitSpace V n).neg_mem (h n hf hV)
  rw [newtonHitLetter,← neg_mul,← mul_neg,neg_sub] at he
  exact he

end QG.Scalar.Laboratory
