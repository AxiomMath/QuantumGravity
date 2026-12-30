import QG.Scalar.Laboratory.Newton.Probes.NewtonHitLadder

/-! Finite-mode polynomials as sequences of bounded operators. A
single polynomial is evaluated with every total number cutoff. Only
its eventual value on the tested square enters the approximation. -/

noncomputable section

open Set Filter MeasureTheory

namespace QG.Scalar.Laboratory

open ScalarModel Boson

set_option autoImplicit false
set_option synthInstance.maxSize 4096

/-- Products may raise and lower at intermediate counts above the
tested square. The argument of the sequence is the auxiliary cut. -/
def newtonHitAlgebra (V : Set Space3) : Subalgebra ℂ (ℕ → Op completedHilbert) :=
  Algebra.adjoin ℂ {A | ∃ (f : Amp) (hf : Amplitude f),
    (∀ᵐ k ∂volume, k ∉ V → f k = 0) ∧
      (A = (fun m => newtonHitLower m hf) ∨ A = (fun m => (newtonHitLower m hf).adjoint))}

theorem newtonHitAlgebra_lower {V : Set Space3} {f : Amp} (hf : Amplitude f)
    (hV : ∀ᵐ k ∂volume, k ∉ V → f k = 0) :
    (fun m => newtonHitLower m hf) ∈ newtonHitAlgebra V :=
  Algebra.subset_adjoin ⟨f,hf,hV,Or.inl rfl⟩

theorem newtonHitAlgebra_raise {V : Set Space3} {f : Amp} (hf : Amplitude f)
    (hV : ∀ᵐ k ∂volume, k ∉ V → f k = 0) :
    (fun m => (newtonHitLower m hf).adjoint) ∈ newtonHitAlgebra V :=
  Algebra.subset_adjoin ⟨f,hf,hV,Or.inr rfl⟩

theorem newtonHitAlgebra_mono {V W : Set Space3} (h : V ⊆ W) :
    newtonHitAlgebra V ≤ newtonHitAlgebra W := by
  apply Algebra.adjoin_mono
  rintro _ ⟨f,hf,hV,hA⟩
  exact ⟨f,hf,hV.mono fun _ hk hu => hk (fun h' => hu (h h')),hA⟩

/-- Polynomial matrices on the whole square through n, including
all untouched modes. -/
def newtonHitForms (V : Set Space3) (n : ℕ) : Submodule ℂ (Op completedHilbert) where
  carrier := {X | ∃ A ∈ newtonHitAlgebra V, ∀ᶠ m in atTop, newtonHitQ n * A m * newtonHitQ n = X}
  zero_mem' := ⟨0,(newtonHitAlgebra V).zero_mem,Eventually.of_forall fun _ => by simp⟩
  add_mem' := by
    rintro X Y ⟨A,hA,hX⟩ ⟨B,hB,hY⟩
    refine ⟨A+B,(newtonHitAlgebra V).add_mem hA hB,?_⟩
    filter_upwards [hX,hY] with m h₁ h₂
    rw [Pi.add_apply,mul_add,add_mul,h₁,h₂]
  smul_mem' := by
    rintro z X ⟨A,hA,hX⟩
    refine ⟨z • A,(newtonHitAlgebra V).toSubmodule.smul_mem z hA,?_⟩
    filter_upwards [hX] with m hm
    rw [Pi.smul_apply,mul_smul_comm,smul_mul_assoc,hm]

/-- The closure is taken separately on every bounded count square. -/
def newtonHitSpace (V : Set Space3) (n : ℕ) : Submodule ℂ (Op completedHilbert) :=
  (newtonHitForms V n).topologicalClosure

theorem newtonHitSpace_closed (V : Set Space3) (n : ℕ) :
    IsClosed (newtonHitSpace V n : Set (Op completedHilbert)) :=
  (newtonHitForms V n).isClosed_topologicalClosure

theorem newtonHitSpace_mono {V W : Set Space3} (h : V ⊆ W) (n : ℕ) :
    newtonHitSpace V n ≤ newtonHitSpace W n := by
  apply Submodule.topologicalClosure_mono
  rintro X ⟨A,hA,hX⟩
  exact ⟨A,newtonHitAlgebra_mono h hA,hX⟩

theorem newtonHitSpace_mem {V : Set Space3} {n : ℕ} {A : ℕ → Op completedHilbert}
    (hA : A ∈ newtonHitAlgebra V) {X : Op completedHilbert}
    (hX : ∀ᶠ m in atTop, newtonHitQ n * A m * newtonHitQ n = X) :
    X ∈ newtonHitSpace V n :=
  (newtonHitForms V n).le_topologicalClosure ⟨A,hA,hX⟩

theorem newtonHitSpace_map {V W : Set Space3} {n k : ℕ}
    (F : Op completedHilbert → Op completedHilbert) (hf : Continuous F)
    (hF : ∀ X ∈ newtonHitForms V k, F X ∈ newtonHitSpace W n)
    {X : Op completedHilbert} (hX : X ∈ newtonHitSpace V k) :
    F X ∈ newtonHitSpace W n :=
  closure_minimal (show (newtonHitForms V k : Set (Op completedHilbert)) ⊆
    F ⁻¹' (newtonHitSpace W n : Set (Op completedHilbert)) from fun _ h => hF _ h)
    ((newtonHitSpace_closed W n).preimage hf) hX

end QG.Scalar.Laboratory
