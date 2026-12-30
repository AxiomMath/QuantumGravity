import QG.Scalar.Laboratory.Newton.Probes.NewtonHitAction
import QG.Scalar.Laboratory.Newton.Probes.NewtonHitStable

/-! Single annihilator test for the compressed Wick generator. The
two external cuts act on the full space, including all spectator modes. -/

noncomputable section

open Set Filter MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Laboratory

open ScalarModel Boson

set_option autoImplicit false
set_option synthInstance.maxSize 4096

variable {f : Amp} {n : ℕ}

/-- Probe the operator by a single annihilator. The sign here is the
one in the canonical commutator, opposite to the Stone bracket. -/
def newtonHitLetter (n : ℕ) (hf : Amplitude f) (A : Op completedHilbert) : Op completedHilbert :=
  let L := newtonHitLower (n+1) hf
  newtonHitQ n * (L * A - A * L) * newtonHitQ n

theorem newtonHitLetter_eq (hf : Amplitude f) {m : ℕ} (h : n < m)
    (A : Op completedHilbert) :
    newtonHitLetter n hf A =
      newtonHitQ n * (newtonHitLower m hf * A - A * newtonHitLower m hf) * newtonHitQ n := by
  unfold newtonHitLetter
  simp only [mul_sub,sub_mul,← mul_assoc]
  rw [newtonHitLower_left h hf,newtonHitLower_left (Nat.lt_succ_self n) hf,
    mul_assoc (newtonHitQ n * A) _ (newtonHitQ n),
    mul_assoc (newtonHitQ n * A) (newtonHitLower m hf) (newtonHitQ n),
    newtonHitLower_right h.le hf,newtonHitLower_right (Nat.le_succ n) hf]

theorem newtonHitLetter_square (n : ℕ) (hf : Amplitude f) (A : Op completedHilbert) :
    newtonHitLetter n hf (newtonHitQ (n+1) * A * newtonHitQ (n+1)) =
      newtonHitLetter n hf A := by
  let L := newtonHitLower (n+1) hf
  let P := newtonHitQ (n+1)
  let Q := newtonHitQ n
  have hL : L * P = L := newtonHitLower_right le_rfl hf
  have hR : P * L = L := by
    have he := newtonHitLower_right (Nat.le_succ (n+1)) hf
    rw [← show newtonHitLower (n+2) hf * P = L from he,
      ← mul_assoc, newtonHitLower_left (Nat.lt_succ_self (n+1))]
  have hQP : Q * P = Q := (newtonHitQ_mul (Nat.le_succ n)).1
  have hPQ : P * Q = Q := (newtonHitQ_mul (Nat.le_succ n)).2
  change Q * (L * (P * A * P) - P * A * P * L) * Q = Q * (L * A - A * L) * Q
  rw [← mul_assoc L, ← mul_assoc L, hL, mul_assoc (P*A),hR,mul_sub,sub_mul,
    mul_assoc _ _ Q,mul_assoc _ P Q,hPQ,← mul_assoc Q (P*A),← mul_assoc Q P A,hQP]
  simp only [mul_assoc,mul_sub,sub_mul]

theorem newtonHitLetter_continuous (n : ℕ) (hf : Amplitude f) :
    Continuous (newtonHitLetter n hf) := by
  unfold newtonHitLetter
  fun_prop

/-- To test a limit of translated polynomials it suffices to represent
the square through one additional particle. -/
theorem newtonHitLetter_mem {V : Set Space3} (hf : Amplitude f)
    (hV : ∀ᵐ k ∂volume, k ∉ V → f k = 0)
    {A : ℕ → Op completedHilbert} (hA : A ∈ newtonHitAlgebra V)
    {X : Op completedHilbert} (hX : ∀ᶠ m in atTop,
      newtonHitQ (n+1) * A m * newtonHitQ (n+1) =
      newtonHitQ (n+1) * X * newtonHitQ (n+1)) :
    newtonHitLetter n hf X ∈ newtonHitSpace V n := by
  let S := newtonHitAlgebra V
  have hL := newtonHitAlgebra_lower hf hV
  apply newtonHitSpace_mem (S.sub_mem (S.mul_mem hL hA) (S.mul_mem hA hL))
  filter_upwards [hX,eventually_gt_atTop n] with m hm hn
  simp only [Pi.sub_apply,Pi.mul_apply]
  rw [← newtonHitLetter_eq hf hn,← newtonHitLetter_square n hf (A m),hm,newtonHitLetter_square]

/-- M is the closed space of approximants for a reached shell,
and is zero for a disjoint shell. -/
def NewtonHitContact (V : Set Space3) (n : ℕ)
    (M : Submodule ℂ (Op completedHilbert)) (A : Op completedHilbert) : Prop :=
  ∀ {f : Amp} (hf : Amplitude f), (∀ᵐ k ∂volume, k ∉ V → f k = 0) →
    newtonHitLetter n hf A ∈ M

namespace NewtonHitContact

variable {V : Set Space3} {M : Submodule ℂ (Op completedHilbert)}
    {A B : Op completedHilbert}

theorem zero : NewtonHitContact V n M 0 := by
  intro f hf _
  simp [newtonHitLetter]

theorem add (ha : NewtonHitContact V n M A) (hb : NewtonHitContact V n M B) :
    NewtonHitContact V n M (A+B) := by
  intro f hf hV
  have he : newtonHitLetter n hf (A+B) = newtonHitLetter n hf A + newtonHitLetter n hf B := by
    simp only [newtonHitLetter,mul_add,add_mul,mul_sub,sub_mul]
    abel
  rw [he]
  exact M.add_mem (ha hf hV) (hb hf hV)

theorem smul (ha : NewtonHitContact V n M A) (z : ℂ) :
    NewtonHitContact V n M (z • A) := by
  intro f hf hV
  have he : newtonHitLetter n hf (z • A) = z • newtonHitLetter n hf A := by
    simp only [newtonHitLetter,mul_smul_comm,smul_mul_assoc,smul_sub,mul_sub,sub_mul]
  rw [he]
  exact M.smul_mem _ (ha hf hV)

theorem action {Φ : Op completedHilbert ≃⋆+* Op completedHilbert}
    (ha : NewtonHitContact V n M A) (h : NewtonHitAction V Φ)
    (hi : NewtonHitAction V Φ.symm) (hM : ∀ X ∈ M, Φ X ∈ M) :
    NewtonHitContact V n M (Φ A) := by
  intro f hf hV
  obtain ⟨g,hg,hgV,hgEq⟩ := hi.lower hf hV
  have he : newtonHitLetter n hf (Φ A) = Φ (newtonHitLetter n hg A) := by
    simp only [newtonHitLetter, map_mul, map_sub,h.count,← hgEq,StarRingEquiv.apply_symm_apply]
  rw [he]
  exact hM _ (ha hg hgV)

theorem limit {ι : Type*} {l : Filter ι} [l.NeBot] {F : ι → Op completedHilbert}
    (hM : IsClosed (M : Set (Op completedHilbert))) (h : ∀ᶠ i in l, NewtonHitContact V n M (F i))
    (ht : Tendsto F l (nhds A)) : NewtonHitContact V n M A := by
  intro f hf hV
  exact hM.mem_of_tendsto (((newtonHitLetter_continuous n hf).tendsto A).comp ht)
    (h.mono fun _ hi => hi hf hV)

end NewtonHitContact

end QG.Scalar.Laboratory
