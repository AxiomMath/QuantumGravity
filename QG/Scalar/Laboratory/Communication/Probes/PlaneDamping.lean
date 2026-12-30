import QG.Scalar.Laboratory.Communication.Probes.PlaneNumber
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.PSeries

/-! Polynomial occupation multipliers on graph-bounded vectors and a
summable inverse power on the finite-axis occupation space. -/

noncomputable section
open scoped BigOperators

namespace QG.Scalar.Measurements.Laboratory.PlaneDamping

open ScalarModel Recognition Canonical.InstalledSupply PlanePrice PlaneNumber

variable {c : Constants} {x : Realized c} {ι : Type} [Fintype ι]

/-- A uniform higher graph order pays for any prescribed power of the
occupation multiplier. -/
theorem power_price (D : Columns x.H (ι → ℕ)) {E : Spectrum x.H}
    {Q P : ι → Spectrum x.H} (hE : E.nonnegative)
    (hL : ∀ i, ladderAt D (LinearIsometryEquiv.refl ℂ x.H.E) (Q i) (P i) i)
    (hQ : FieldOrders E Q) (hP : FieldOrders E P) (m q : ℕ) :
    ∃ n : ℕ, m ≤ n ∧ ∃ C : ℝ, 1 ≤ C ∧
      ∀ v b, E.graphBound n v b → ∃ z, E.graphBound m z (C * b) ∧
        ∀ a, (D.V a).toContinuousLinearMap.adjoint z =
          (1 + ∑ i, (a i : ℝ)) ^ q • (D.V a).toContinuousLinearMap.adjoint v := by
  induction q generalizing m with
  | zero =>
    refine ⟨m, le_rfl, 1, le_rfl, fun v b hv => ⟨v, ?_, ?_⟩⟩
    · simpa only [one_mul] using hv
    · intro a
      simp only [pow_zero, one_smul]
  | succ q ih =>
    obtain ⟨k, hk, A, hA, hOne⟩ := one_price D hE hL hQ hP m
    obtain ⟨n, hn, B, hB, hPow⟩ := ih k
    refine ⟨n, hk.trans hn, A * B, one_le_mul_of_one_le_of_one_le hA hB, ?_⟩
    intro v b hv
    obtain ⟨u, hu, hCoeffU⟩ := hPow v b hv
    obtain ⟨z, hz, hCoeffZ⟩ := hOne u (B * b) hu
    refine ⟨z, by simpa only [mul_assoc] using hz, ?_⟩
    intro a
    rw [hCoeffZ a, hCoeffU a, smul_smul, pow_succ']

private theorem summable_coordinate_product
    {f : ℕ → ℝ} (hf : Summable f) (hNonneg : 0 ≤ f) (d : ℕ) :
    Summable (fun a : Fin d → ℕ => ∏ i, f (a i)) := by
  induction d with
  | zero => exact Summable.of_finite
  | succ d ih =>
    let e := Fin.consEquiv (fun _ : Fin (d + 1) => ℕ)
    apply e.summable_iff.mp
    refine (hf.mul_of_nonneg ih hNonneg
      (fun a => Finset.prod_nonneg (fun i _ => hNonneg (a i)))).congr ?_
    intro a
    simp only [Function.comp_apply, e, Fin.consEquiv_apply, Fin.prod_univ_succ,
      Fin.cons_zero, Fin.cons_succ]

/-- The inverse occupation weight is summable over all multi-indices,
including when the set of axes is empty. -/
theorem summable_inverse_weight :
    Summable (fun a : ι → ℕ =>
      ((1 + ∑ i, (a i : ℝ)) ^ (2 * Fintype.card ι + 2))⁻¹) := by
  classical
  let f (n : ℕ) : ℝ := ((1 + (n : ℝ)) ^ 2)⁻¹
  have hf : Summable f := by
    have hp : Summable (fun n : ℕ => ((n : ℝ) ^ 2)⁻¹) :=
      Real.summable_nat_pow_inv.mpr (by decide)
    simpa only [f, Nat.cast_add, Nat.cast_one, add_comm] using
      (summable_nat_add_iff 1).mpr hp
  have hNonneg : 0 ≤ f := fun n => by
    dsimp [f]
    positivity
  let e := Fintype.equivFin ι
  have hProduct : Summable (fun a : ι → ℕ => ∏ i, f (a i)) := by
    apply (e.symm.arrowCongr (Equiv.refl ℕ)).summable_iff.mp
    convert summable_coordinate_product hf hNonneg (Fintype.card ι) using 1
    ext a
    exact e.prod_comp (fun j => f (a j))
  refine .of_nonneg_of_le (fun a => by positivity) (fun a => ?_) hProduct
  let w : ℝ := 1 + ∑ i, (a i : ℝ)
  have hw : 1 ≤ w := by
    dsimp [w]
    exact le_add_of_nonneg_right (Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _))
  have hwPos : 0 < w := zero_lt_one.trans_le hw
  change (w ^ (2 * Fintype.card ι + 2))⁻¹ ≤ ∏ i, f (a i)
  calc
    (w ^ (2 * Fintype.card ι + 2))⁻¹ ≤ (w ^ (2 * Fintype.card ι))⁻¹ :=
      inv_anti₀ (pow_pos hwPos _) (pow_le_pow_right₀ hw (Nat.le_add_right _ _))
    _ = ∏ _ : ι, (w ^ 2)⁻¹ := by rw [Finset.prod_const, Finset.card_univ, pow_mul, inv_pow]
    _ ≤ ∏ i, f (a i) := by
      refine Finset.prod_le_prod₀ (fun _ _ => inv_nonneg.mpr (pow_nonneg hwPos.le _))
        (fun i _ => ?_)
      have hi : 1 + (a i : ℝ) ≤ w := by
        exact add_le_add (le_refl (1 : ℝ))
          (Finset.single_le_sum (f := fun j => (a j : ℝ))
            (fun j _ => Nat.cast_nonneg (a j)) (Finset.mem_univ i))
      exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hi _)

end QG.Scalar.Measurements.Laboratory.PlaneDamping
