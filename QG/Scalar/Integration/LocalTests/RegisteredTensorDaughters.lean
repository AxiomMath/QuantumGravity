import QG.Scalar.Integration.LocalTests.RegisteredTensorProfile

/-! Symmetry, screen, support and mate identities for the registered tensor profile. -/

noncomputable section

open scoped ComplexConjugate

namespace QG.Scalar.Integration.RegisteredTensor

open ScalarModel Boson Boson.TensorTests
open Fields.ScalarConversion (annulus bump bump_support)
open private bumpArgument from QG.Scalar.Fields.Occupation.ScalarConversion
open private momentumSquare plane tensorCoeff from QG.Boson.TensorTests.Screen

set_option autoImplicit false

/-- Relabelling the daughters preserves the profile at fixed incident fibre. -/
theorem profile_perm (a : ℝ) (j : ℕ) (v : Fibre) (k : Shell 2) (s : Spins 2)
    (σ : Equiv.Perm (Fin 2)) :
    profile a j ((k ∘ σ) 0 + (k ∘ σ) 1) ((k ∘ σ) 0) v (s ∘ σ) =
      profile a j (k 0 + k 1) (k 0) v s := by
  have hne : (1 : Fin 2) ≠ 0 := by decide
  by_cases h : σ 0 = 0
  · have h₁ : σ 1 = 1 :=
      Fin.eq_one_of_ne_zero _ (fun e => hne (σ.injective (e.trans h.symm)))
    simp only [profile, raw, overlap, Function.comp_apply, h, h₁]
  · have h₀ : σ 0 = 1 := Fin.eq_one_of_ne_zero _ h
    have h₁ : σ 1 = 0 := by
      by_contra e
      exact hne (σ.injective ((Fin.eq_one_of_ne_zero _ e).trans h₀.symm))
    simp only [profile, raw, Function.comp_apply, h₀, h₁, add_sub_cancel_left]
    rw [add_comm (k 1) (k 0), mul_comm (bump a j (k 1)), add_comm (contraction v (k 1))]
    simp only [overlap, Function.comp_apply, h₀, h₁,
      mul_comm (screenCoordinate _ (k 1) (s 1))]

private theorem screen_finsetSum {ι : Type*} {k : Space3} (t : Finset ι) (f : ι → Fibre)
    (hf : ∀ i ∈ t, Screen k (f i)) : Screen k (∑ i ∈ t, f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using screen_zero k
  | insert i t hi ih =>
    rw [Finset.sum_insert hi]
    exact screen_add (hf i (Finset.mem_insert_self i t))
      (ih fun u hu => hf u (Finset.mem_insert_of_mem hu))

private theorem weighted_screen (k : Space3) (w : Axis → Axis → ℂ) :
    Screen k (fun d => ∑ x, ∑ y, w x y * screenCoordinate (tt x y) k d) := by
  have h : Screen k (∑ x, ∑ y, w x y • screenCoordinate (tt x y) k) :=
    screen_finsetSum Finset.univ _ fun x _ =>
      screen_finsetSum Finset.univ _ fun y _ =>
        screen_smul (w x y) (screenCoordinate_screen (tt x y) k)
  have hf : (∑ x, ∑ y, w x y • screenCoordinate (tt x y) k) =
      (fun d => ∑ x, ∑ y, w x y * screenCoordinate (tt x y) k d) := by
    funext d
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact hf ▸ h

/-- Each daughter satisfies the tensor screen at its own momentum. -/
theorem profile_screen (a : ℝ) (j : ℕ) (v : Fibre) (k : Shell 2) (s : Spins 2)
    (i : Fin 2) :
    Screen (k i) (fun d => profile a j (k 0 + k 1) (k 0) v (Function.update s i d)) := by
  have hs : Screen (k i) (fun d => overlap (k 0) (k 1) (Function.update s i d)) := by
    by_cases hi : i = 0
    · subst i
      simpa only [overlap, Function.update_self, Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0),
        mul_comm] using
        weighted_screen (k 0) (fun x y => screenCoordinate (tt x y) (k 1) (s 1))
    · rw [Fin.eq_one_of_ne_zero _ hi]
      simpa only [overlap, Function.update_self, Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
        using weighted_screen (k 1) (fun x y => screenCoordinate (tt x y) (k 0) (s 0))
  let c : ℂ := ((bump a j (k 0) * bump a j (k 1) : ℝ) : ℂ) *
    (contraction v (k 0) + contraction v (k 1)) / Real.sqrt (mass a j (k 0 + k 1))
  have hf : (fun d => profile a j (k 0 + k 1) (k 0) v (Function.update s i d)) =
      c • (fun d => overlap (k 0) (k 1) (Function.update s i d)) := by
    funext d
    simp only [profile, raw, c, add_sub_cancel_left, Pi.smul_apply, smul_eq_mul, div_eq_mul_inv]
    ac_rfl
  rw [hf]
  exact screen_smul c hs

/-- A nonzero entry has two tensor components in the registered annulus. -/
theorem profile_support {a : ℝ} (ha : 0 < a) (j : ℕ) (v : Fibre) (k : Shell 2)
    (s : Spins 2) (h : profile a j (k 0 + k 1) (k 0) v s ≠ 0) :
    ∀ i, s i ≠ sc ∧ k i ∈ annulus a j := by
  intro i
  have hi : i = 0 ∨ i = 1 :=
    if h₀ : i = 0 then Or.inl h₀ else Or.inr (Fin.eq_one_of_ne_zero _ h₀)
  rcases hi with rfl | rfl
  all_goals
    constructor
    · intro hs
      exact h (by simp [profile, raw, overlap, hs, screenCoordinate, tt, sc])
    · rw [← bump_support ha j, Function.mem_support]
      intro hb
      apply h
      simp only [profile, raw, add_sub_cancel_left]
      simp [hb]

private theorem bump_neg (a : ℝ) (j : ℕ) (k : Space3) :
    bump a j (-k) = bump a j k := by
  simp only [bump, bumpArgument, norm_neg]

private theorem plane_neg (k : Space3) (x i : Axis) : plane (-k) x i = plane k x i := by
  simp only [plane, momentumSquare, PiLp.neg_apply, neg_sq, neg_div, neg_mul_neg]

private theorem screenCoordinate_mate (x y : Axis) (k : Space3) (b : Component) :
    screenCoordinate (tt x y) (-k) b = conj (screenCoordinate (tt x y) k b) := by
  rcases b with ⟨i, j⟩ | b
  · by_cases hk : k = 0
    · simp [tt, screenCoordinate, hk]
    · simp only [tt, screenCoordinate, neg_eq_zero, ite_eq_right hk, tensorCoeff, plane_neg,
        Complex.conj_ofReal]
  · simp [tt, screenCoordinate]

private theorem contraction_mate (v : Fibre) (k : Space3) :
    contraction (fun d => conj (v d)) (-k) = conj (contraction v k) := by
  simp only [contraction, PiLp.neg_apply, Complex.ofReal_neg, neg_mul_neg, map_sum, map_mul,
    Complex.conj_ofReal]

private theorem overlap_mate (k l : Space3) (s : Spins 2) :
    overlap (-k) (-l) s = conj (overlap k l s) := by
  simp only [overlap, map_sum, map_mul, screenCoordinate_mate]

/-- Reversing both momenta and conjugating the incident fibre conjugates the profile. -/
theorem profile_mate (a : ℝ) (j : ℕ) (p k : Space3) (v : Fibre) (s : Spins 2) :
    profile a j (-p) (-k) (fun d => conj (v d)) s = conj (profile a j p k v s) := by
  have h : -p - (-k) = -(p - k) := by abel
  simp only [profile, raw, h, bump_neg, contraction_mate, overlap_mate, mass, norm_neg,
    map_div₀, map_mul, map_add, Complex.conj_ofReal]


end QG.Scalar.Integration.RegisteredTensor
