import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! From the inverse at the centre and bounded operator derivatives,
recover bounds on the successive derivatives of the same solution. -/

noncomputable section
open scoped ContDiff
namespace QG.Scalar.Geometry.Dirichlet

variable {X V W : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- In the differentiated equation the highest derivative of the
unknown is multiplied by the original operator. Every term priced by
the operator derivatives uses a strictly lower derivative of the unknown. -/
theorem inverseJet_norm_le {n : ℕ} (x : X) (A : X → V →L[ℝ] W)
    (u : X → V) (v : X → W) (T : V ≃L[ℝ] W)
    (hA : ContDiff ℝ n A) (hu : ContDiff ℝ n u) (hv : ContDiff ℝ n v)
    (hT : T.toContinuousLinearMap = A x) (he : ∀ y, A y (u y) = v y) :
    ‖iteratedFDeriv ℝ n u x‖ ≤ ‖T.symm.toContinuousLinearMap‖ *
      (‖iteratedFDeriv ℝ n v x‖ +
        ∑ i ∈ (Finset.range (n + 1)).erase 0,
          (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i A x‖ * ‖iteratedFDeriv ℝ (n - i) u x‖) := by
  let B : X → V →L[ℝ] W := A - fun _ => A x
  let p : X → W := fun y => B y (u y)
  let q : X → W := v - p
  have hB : ContDiff ℝ n B := hA.sub contDiff_const
  have hp : ContDiff ℝ n p := hB.clm_apply hu
  have hq : ContDiff ℝ n q := hv.sub hp
  have huq : u = T.symm.toContinuousLinearMap ∘ q := by
    funext y
    have H : q y = T (u y) := by
      change v y - (A y - A x) (u y) = T (u y)
      rw [sub_apply, he, sub_sub_cancel, ← hT, ContinuousLinearEquiv.coe_coe]
    simp only [Function.comp_apply, H, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.symm_apply_apply]
  have hnorm : ‖iteratedFDeriv ℝ n (T.symm.toContinuousLinearMap ∘ q) x‖ ≤
      ‖T.symm.toContinuousLinearMap‖ * ‖iteratedFDeriv ℝ n q x‖ :=
    T.symm.toContinuousLinearMap.norm_iteratedFDeriv_comp_left hq.contDiffAt
      (show (n : ℕ∞ω) ≤ n from le_rfl)
  have hpbound := norm_iteratedFDeriv_clm_apply hB hu x
    (show (n : ℕ∞ω) ≤ n from le_rfl)
  let rest (i : ℕ) := (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i B x‖ * ‖iteratedFDeriv ℝ (n-i) u x‖
  have hzero : rest 0 = 0 := by
    simp only [rest, norm_iteratedFDeriv_zero, B, Pi.sub_apply, sub_self, norm_zero, mul_zero, zero_mul]
  have hsum : (∑ i ∈ Finset.range (n+1), rest i) =
      ∑ i ∈ (Finset.range (n+1)).erase 0,
        (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i A x‖ * ‖iteratedFDeriv ℝ (n - i) u x‖ := by
    rw [← Finset.sum_erase_add _ rest (Finset.mem_range.mpr (Nat.zero_lt_succ n)), hzero, add_zero]
    apply Finset.sum_congr rfl
    intro i hi
    obtain ⟨hne,hi⟩ := Finset.mem_erase.mp hi
    have hin : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    have hder : iteratedFDeriv ℝ i B = iteratedFDeriv ℝ i A := by
      unfold B
      rw [iteratedFDeriv_sub (hA.of_le (by exact_mod_cast hin)) contDiff_const,
        iteratedFDeriv_const_of_ne hne,sub_zero]
    simp only [rest,hder]
  have hpb := hpbound.trans_eq hsum
  calc
    ‖iteratedFDeriv ℝ n u x‖ ≤ ‖T.symm.toContinuousLinearMap‖ *
        ‖iteratedFDeriv ℝ n q x‖ := by
          rw [← huq] at hnorm
          exact hnorm
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      rw [show iteratedFDeriv ℝ n q x = iteratedFDeriv ℝ n v x - iteratedFDeriv ℝ n p x from
        iteratedFDeriv_sub_apply hv.contDiffAt hp.contDiffAt]
      exact (norm_sub_le _ _).trans (add_le_add (le_refl _) hpb)

/-- Uniform bounds on the input operator jets and the inverse at the
centre give one finite bound for the solution jets of every order up
to the prescribed order. -/
theorem inverseJet_bound {C M : ℝ} (hC : 0 ≤ C) (hM : 0 ≤ M) (s : ℕ) :
    ∃ B ≥ (0 : ℝ), ∀ (A : X → V →L[ℝ] W) (u : X → V) (v : X → W)
      (T : V ≃L[ℝ] W) (x : X) (L : ℝ), 0 ≤ L →
      ContDiff ℝ s A → ContDiff ℝ s u → ContDiff ℝ s v →
      T.toContinuousLinearMap = A x → (∀ y, A y (u y) = v y) →
      ‖T.symm.toContinuousLinearMap‖ ≤ C →
      (∀ i ≤ s, ‖iteratedFDeriv ℝ i A x‖ ≤ M) →
      (∀ i ≤ s, ‖iteratedFDeriv ℝ i v x‖ ≤ L) →
      ∀ n ≤ s, ‖iteratedFDeriv ℝ n u x‖ ≤ B * L := by
  induction s with
  | zero =>
    refine ⟨C,hC,fun A u v T x L hL _ _ _ hT he hInv _ hV n hn => ?_⟩
    have hn' : n = 0 := Nat.le_zero.mp hn
    subst n
    rw [norm_iteratedFDeriv_zero]
    have heq : u x = T.symm (v x) := by
      rw [← he, ← hT, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply]
    rw [heq]
    have hv := hV 0 le_rfl
    rw [norm_iteratedFDeriv_zero] at hv
    exact (T.symm.toContinuousLinearMap.le_opNorm _).trans
      (mul_le_mul hInv hv (norm_nonneg _) hC)
  | succ s ih =>
    obtain ⟨B,hB,hb⟩ := ih
    let k := s + 1
    let factors : Finset ℕ := (Finset.range (k+1)).erase 0
    let N : ℝ := ∑ i ∈ factors, (k.choose i : ℝ) * M * B
    have hN : 0 ≤ N := Finset.sum_nonneg (fun _ _ => by positivity)
    let D := max B (C * (1 + N))
    have hD : 0 ≤ D := hB.trans (le_max_left _ _)
    refine ⟨D,hD,fun A u v T x L hL hA hu hv hT he hInv hA' hv' n hn => ?_⟩
    have hlow (i : ℕ) (hi : i ≤ s) : ‖iteratedFDeriv ℝ i u x‖ ≤ B * L :=
      hb A u v T x L hL (hA.of_le (by norm_cast; omega)) (hu.of_le (by norm_cast; omega))
        (hv.of_le (by norm_cast; omega)) hT he hInv
        (fun j hj => hA' j (by omega)) (fun j hj => hv' j (by omega)) i hi
    by_cases hns : n ≤ s
    · exact (hlow n hns).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hL)
    have heqn : n = k := by dsimp only [k]; omega
    subst n
    have hsum : (∑ i ∈ factors, (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i A x‖ *
        ‖iteratedFDeriv ℝ (k-i) u x‖) ≤ N * L := by
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro i hi
      obtain ⟨hne,hirange⟩ := Finset.mem_erase.mp hi
      have hi₁ : i ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hirange)
      have hi₂ : k - i ≤ s := Nat.le_of_lt_succ (Nat.sub_lt (Nat.zero_lt_succ s) (Nat.pos_of_ne_zero hne))
      rw [mul_assoc ((k.choose i : ℝ) * M) B L]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hA' i hi₁) (by positivity))
        (hlow _ hi₂) (norm_nonneg _) (by positivity)
    refine (inverseJet_norm_le x A u v T hA hu hv hT he).trans ?_
    calc
      _ ≤ C * (L + N * L) := mul_le_mul hInv
        (add_le_add (hv' k le_rfl) hsum) (by positivity) hC
      _ = (C * (1 + N)) * L := by ring
      _ ≤ D * L := mul_le_mul_of_nonneg_right (le_max_right _ _) hL

end QG.Scalar.Geometry.Dirichlet
