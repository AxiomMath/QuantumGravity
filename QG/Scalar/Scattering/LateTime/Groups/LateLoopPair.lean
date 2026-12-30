import QG.Scalar.Scattering.LateTime.Groups.LateLiftHistory

/-! Ordered degree expansion and hard loop-order bounds for paired histories. -/

noncomputable section

open Set ContinuousLinearMap
open scoped InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel

variable {c : Constants} {x : Realized c} {ι : Type} [Fintype ι] {k j : ℕ}

/-- Distribute the sum at each step while retaining the order of the factors. -/
theorem late_ordered_sum (T : Fin k → ι → Op x.H) :
    orderedEndProduct id (fun i => ∑ z, T i z) =
      ∑ w : Fin k → ι, orderedEndProduct id (fun i => T i (w i)) := by
  induction k with
  | zero => simp [orderedEndProduct]
  | succ k ih =>
    change (∑ z, T (Fin.last k) z) * orderedEndProduct id (fun i : Fin k => ∑ z, T i.castSucc z) = _
    rw [ih (fun i => T i.castSucc), Finset.sum_mul]
    rw [← (Fin.snocEquiv (fun _ : Fin (k + 1) => ι)).sum_comp, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro z _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro w _
    simp only [orderedEndProduct, id_eq, Fin.snocEquiv, Equiv.coe_fn_mk, Fin.snoc_castSucc,
      Fin.snoc_last]

omit [Fintype ι] in
/-- A specified history costs the product of its operator bounds, with
the power of the energy cutoff given by the sum of its degrees. -/
theorem late_ordered_norm (d : ι → ℕ) (T : Fin k → ι → Op x.H) {B R : ℝ}
    (hB : 0 < B) (hR : 0 ≤ R) (ht : ∀ i z, ‖T i z‖ ≤ R * B ^ d z)
    (w : Fin k → ι) (u : x.H.E) :
    ‖orderedEndProduct id (fun i => T i (w i)) u‖ ≤ R ^ k * B ^ (∑ i, d (w i)) * ‖u‖ := by
  induction k with
  | zero => simp [orderedEndProduct, one_apply_eq_self]
  | succ k ih =>
    let v := orderedEndProduct id (fun i : Fin k => T i.castSucc (w i.castSucc)) u
    have hv := ih (fun i => T i.castSucc) (fun i z => ht i.castSucc z) (fun i => w i.castSucc)
    have hB₀ := hB.le
    change ‖T (Fin.last k) (w (Fin.last k)) v‖ ≤ _
    calc
      _ ≤ ‖T (Fin.last k) (w (Fin.last k))‖ * ‖v‖ := le_opNorm _ _
      _ ≤ (R * B ^ d (w (Fin.last k))) * (R ^ k * B ^ (∑ i : Fin k, d (w i.castSucc)) * ‖u‖) :=
        mul_le_mul (ht (Fin.last k) _) hv (norm_nonneg _) (by positivity)
      _ = _ := by
        rw [Fin.sum_univ_castSucc, pow_succ, pow_add]
        ring

/-- When orders below D vanish, the paired sums cost B^D. -/
theorem late_price_pair (u v : x.H.E) (D : ℕ) (d : ι → ℕ)
    (T : Fin k → ι → Op x.H) (S : Fin j → ι → Op x.H) {B R : ℝ}
    (hB : B ∈ Ioc 0 1) (hR : 0 ≤ R)
    (ht : ∀ i z, ‖T i z‖ ≤ R * B ^ d z) (hsz : ∀ i z, ‖S i z‖ ≤ R * B ^ d z)
    (hmiss : ∀ (z : Fin k → ι) (w : Fin j → ι), (∑ i, d (z i)) + (∑ i, d (w i)) < D →
      ⟪orderedEndProduct id (fun i => S i (w i)) v,
        orderedEndProduct id (fun i => T i (z i)) u⟫_ℂ = 0) :
    ‖⟪orderedEndProduct id (fun i => ∑ z, S i z) v,
      orderedEndProduct id (fun i => ∑ z, T i z) u⟫_ℂ‖ ≤
      ((Fintype.card ι : ℝ) * R) ^ (k + j) * B ^ D * ‖u‖ * ‖v‖ := by
  let L := R ^ (k + j) * B ^ D * ‖u‖ * ‖v‖
  let Vb (w : Fin j → ι) := orderedEndProduct id (fun i => S i (w i)) v
  let Ub (w : Fin k → ι) := orderedEndProduct id (fun i => T i (w i)) u
  have hL : 0 ≤ L := by dsimp only [L]; positivity [hB.1]
  have hword (w : Fin j → ι) (z : Fin k → ι) : ‖⟪Vb w, Ub z⟫_ℂ‖ ≤ L := by
    by_cases hd : (∑ i, d (z i)) + (∑ i, d (w i)) < D
    · have hz : ⟪Vb w, Ub z⟫_ℂ = 0 := hmiss z w hd
      rwa [hz, norm_zero]
    · have hunorm := late_ordered_norm d T hB.1 hR ht z u
      have hvnorm := late_ordered_norm d S hB.1 hR hsz w v
      calc
        _ ≤ ‖Vb w‖ * ‖Ub z‖ := norm_inner_le_norm _ _
        _ ≤ (R ^ j * B ^ (∑ i, d (w i)) * ‖v‖) *
            (R ^ k * B ^ (∑ i, d (z i)) * ‖u‖) :=
          mul_le_mul hvnorm hunorm (norm_nonneg _) (by positivity [hB.1])
        _ = R ^ (k + j) * B ^ ((∑ i, d (z i)) + (∑ i, d (w i))) *
            ‖u‖ * ‖v‖ := by rw [pow_add, pow_add]; ring
        _ ≤ L := by
          dsimp only [L]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left
                (pow_le_pow_of_le_one hB.1.le hB.2 (le_of_not_gt hd)) (pow_nonneg hR _))
              (norm_nonneg _)) (norm_nonneg _)
  rw [late_ordered_sum S, late_ordered_sum T]
  simp only [sum_apply, sum_inner, inner_sum]
  rw [Finset.sum_comm]
  change ‖∑ w : Fin j → ι, ∑ z : Fin k → ι, ⟪Vb w, Ub z⟫_ℂ‖ ≤ _
  calc
    _ ≤ ∑ w : Fin j → ι, ‖∑ z : Fin k → ι, ⟪Vb w, Ub z⟫_ℂ‖ := norm_sum_le _ _
    _ ≤ ∑ _w : Fin j → ι, ∑ _z : Fin k → ι, L := by
      apply Finset.sum_le_sum
      intro w _
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun z _ => hword w z)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_pow]
      dsimp only [L]
      rw [mul_pow, pow_add (Fintype.card ι : ℝ)]
      ring

/-- For separated hard packets, every term of insufficient total degree
vanishes in the paired expansion. The surviving terms share the loop power. -/
theorem late_loop_pair (p : Packets x) {r s : ℕ} {U : Set (Shell r)} {V : Set (Shell s)}
    (hr : 2 ≤ r) (hs : 2 ≤ s) (h : Hard U V)
    {u : Sector r} {v : Sector s} (hu : supported U u) (hv : supported V v)
    {a : ℝ} (ha : 0 < a) (d : ι → ℕ)
    (T : Fin k → ι → Op x.H) (S : Fin j → ι → Op x.H) {B R : ℝ}
    (hB : B ∈ Ioc 0 1) (hR : 0 ≤ R)
    (ht : ∀ i z, ‖T i z‖ ≤ R * B ^ d z) (hsz : ∀ i z, ‖S i z‖ ≤ R * B ^ d z)
    (hT : ∀ i z, LateTransfer x (d z + 2) (T i z))
    (hS : ∀ i z, LateTransfer x (d z + 2) (S i z).adjoint) (hk : 2 ≤ k + j) :
    ‖⟪orderedEndProduct id (fun i => ∑ z, S i z) (p.trial a v),
      orderedEndProduct id (fun i => ∑ z, T i z) (p.trial a u)⟫_ℂ‖ ≤
      ((Fintype.card ι : ℝ) * R) ^ (k + j) * B ^ (r + s) *
        ‖p.trial a u‖ * ‖p.trial a v‖ := by
  refine late_price_pair _ _ (r+s) d T S hB hR ht hsz ?_
  intro z w hd
  have hprice :
      (∑ i, (((d (z i) + 2 : ℕ) : ℤ) - 2)) +
        (∑ i, (((d (w i) + 2 : ℕ) : ℤ) - 2)) < (r : ℤ) + s := by
    have hc : ((∑ i, d (z i) : ℕ) : ℤ) + ((∑ i, d (w i) : ℕ) : ℤ) < (r : ℤ) + s := by
      exact_mod_cast hd
    simpa only [Nat.cast_sum, Nat.cast_add, Nat.cast_ofNat, add_sub_cancel_right] using hc
  exact
    late_hard_products p hr hs h hu hv ha (fun i => d (z i) + 2) (fun i => d (w i) + 2)
      (fun i => T i (z i)) (fun i => S i (w i)) (fun i => hT i (z i)) (fun i => hS i (w i))
      hk hprice

end QG.Scalar.Scattering
