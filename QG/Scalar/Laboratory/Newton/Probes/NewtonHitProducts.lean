import QG.Scalar.Laboratory.Newton.Probes.NewtonHitStable

/-! Multiplication by a fixed finite-mode polynomial from either
side, after enlargement of the intermediate square. -/

noncomputable section

open Set Filter

namespace QG.Scalar.Laboratory

open ScalarModel Boson

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

variable {V : Set Space3} {A : ℕ → Op completedHilbert}

private theorem hit_left {n k : ℕ} (h : n ≤ k) (hA : A ∈ newtonHitAlgebra V)
    {Y : Op completedHilbert} (hY : ∀ᶠ m in atTop, newtonHitQ n * A m = Y)
    (hP : Y * newtonHitQ k = Y)
    {Z : Op completedHilbert} (hZ : Z ∈ newtonHitSpace V k) :
    Y * (Z * newtonHitQ n) ∈ newtonHitSpace V n := by
  refine newtonHitSpace_map (fun X => Y * (X * newtonHitQ n)) (by fun_prop) ?_ hZ
  rintro X ⟨B,hB,hX⟩
  apply newtonHitSpace_mem ((newtonHitAlgebra V).mul_mem hA hB)
  filter_upwards [hX,hY] with m h₁ h₂
  rw [Pi.mul_apply,← mul_assoc (newtonHitQ n),h₂,← h₁,mul_assoc _ (newtonHitQ k)
    (newtonHitQ n),(newtonHitQ_mul h).2,← mul_assoc Y,← mul_assoc Y,hP]

private theorem hit_right {n k : ℕ} (h : n ≤ k) (hA : A ∈ newtonHitAlgebra V)
    {X : Op completedHilbert} (hX : ∀ᶠ m in atTop, A m * newtonHitQ n = X)
    (hP : newtonHitQ k * X = X)
    {Z : Op completedHilbert} (hZ : Z ∈ newtonHitSpace V k) :
    newtonHitQ n * Z * X ∈ newtonHitSpace V n := by
  refine newtonHitSpace_map (fun W => newtonHitQ n * W * X) (by fun_prop) ?_ hZ
  rintro W ⟨B,hB,hW⟩
  apply newtonHitSpace_mem ((newtonHitAlgebra V).mul_mem hB hA)
  filter_upwards [hW,hX] with m h₁ h₂
  rw [Pi.mul_apply,← mul_assoc (newtonHitQ n),mul_assoc _ (A m),h₂,← h₁,
    ← mul_assoc (newtonHitQ n),← mul_assoc (newtonHitQ n),(newtonHitQ_mul h).1,
    mul_assoc _ (newtonHitQ k),hP]

theorem newtonHitAlgebra_products (hA : A ∈ newtonHitAlgebra V) (n : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∀ᶠ m in atTop, ∀ Z ∈ newtonHitSpace V k,
      newtonHitQ n * A m * (Z * newtonHitQ n) ∈ newtonHitSpace V n ∧
        newtonHitQ n * Z * (A m * newtonHitQ n) ∈ newtonHitSpace V n := by
  obtain ⟨_,X,Y,_,_,h⟩ := newtonHitAlgebra_stable hA n
  filter_upwards [newtonHitAlgebra_sides hA n,eventually_ge_atTop n] with k hk hnk
  filter_upwards [h,hk] with m hm hp Z hZ
  rw [hm.1,hm.2] at hp ⊢
  exact ⟨hit_left hnk hA (h.mono fun _ hx => hx.2) hp.2 hZ,
    hit_right hnk hA (h.mono fun _ hx => hx.1) hp.1 hZ⟩

end QG.Scalar.Laboratory
