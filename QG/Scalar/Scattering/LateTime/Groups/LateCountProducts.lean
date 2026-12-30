import QG.Scalar.Scattering.LateTime.Groups.LateLiftHistory

/-! Count restrictions for paired ordered products on injected sectors. -/

noncomputable section

open Filter MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel

variable {c : Constants} {x : Realized c}

private theorem lateCountProducts_ordered {k : ℕ} (d : Fin k → ℕ) (T : Fin k → Op x.H)
    (hT : ∀ i, (∀ N w, finiteCount x N w → finiteCount x (N + d i) (T i w)) ∧
      (∀ N w, finiteCount x N w → finiteCount x (N + d i) ((T i).adjoint w))) :
    (∀ N w, finiteCount x N w → finiteCount x (N + ∑ i, d i) (orderedEndProduct id T w)) ∧
      (∀ N w, finiteCount x N w →
        finiteCount x (N + ∑ i, d i) ((orderedEndProduct id T).adjoint w)) := by
  induction k with
  | zero =>
    have hOne : (1 : Op x.H).adjoint = 1 := by
      change star (1 : Op x.H) = 1
      exact star_one _
    simpa only [orderedEndProduct, Finset.univ_eq_empty, Finset.sum_empty, Nat.add_zero,
      hOne, one_apply_eq_self] using
      (show (∀ N w, finiteCount x N w → finiteCount x N w) ∧
        (∀ N w, finiteCount x N w → finiteCount x N w) from ⟨fun _ _ h => h, fun _ _ h => h⟩)
  | succ k ih =>
    let U := orderedEndProduct id (fun i : Fin k => T i.castSucc)
    have hU := ih (fun i => d i.castSucc) (fun i => T i.castSucc) (fun i => hT i.castSucc)
    have hprod : orderedEndProduct id T = T (Fin.last k) * U := rfl
    have hadj : (orderedEndProduct id T).adjoint = U.adjoint * (T (Fin.last k)).adjoint := by
      rw [hprod]
      exact star_mul _ _
    constructor
    · intro N w hw
      rw [hprod, mul_apply_eq_comp, Fin.sum_univ_castSucc, ← Nat.add_assoc]
      exact (hT (Fin.last k)).1 _ _ (hU.1 _ _ hw)
    · intro N w hw
      rw [hadj, mul_apply_eq_comp, Fin.sum_univ_castSucc,
        Nat.add_comm (∑ i : Fin k, d i.castSucc), ← Nat.add_assoc]
      exact hU.2 _ _ ((hT (Fin.last k)).2 _ _ hw)

private theorem lateCountProducts_inner (p : Packets x) {n N : ℕ} {u : Sector n}
    (hu : Ordered (cartesian c u)) (hN : N < n) {w : x.H.E} (hw : finiteCount x N w) :
    ⟪p.inject n u, w⟫_ℂ = 0 := by
  rw [← (x.F.inner _ _).tsum_eq, ← tsum_zero (α := ℂ) (β := ℕ)]
  apply tsum_congr
  intro m
  by_cases hm : n = m
  · subst m
    rw [Boson.sectorInner_congr EventuallyEq.rfl ((finiteCount_iff N w).mp hw n hN)]
    simp [sectorInner]
  · rw [Boson.sectorInner_congr (p.others n u hu m hm) EventuallyEq.rfl]
    simp [sectorInner]

/-- When the number of steps pays for the smaller endpoint occupation,
an underweight pairing cannot reach the larger endpoint. -/
theorem late_count_products (p : Packets x) {r s : ℕ} {u : Sector r} {v : Sector s}
    (hu : Ordered (cartesian c u)) (hv : Ordered (cartesian c v)) {k j : ℕ}
    (d : Fin k → ℕ) (e : Fin j → ℕ) (T : Fin k → Op x.H) (S : Fin j → Op x.H)
    (hT : ∀ i, (∀ N w, finiteCount x N w → finiteCount x (N + d i) (T i w)) ∧
      (∀ N w, finiteCount x N w → finiteCount x (N + d i) ((T i).adjoint w)))
    (hS : ∀ i, (∀ N w, finiteCount x N w → finiteCount x (N + e i) (S i w)) ∧
      (∀ N w, finiteCount x N w → finiteCount x (N + e i) ((S i).adjoint w)))
    (hk : min r s ≤ k + j) (hprice : (∑ i, (d i + 2)) + (∑ i, (e i + 2)) < r + s) :
    ⟪orderedEndProduct id S (p.inject s v), orderedEndProduct id T (p.inject r u)⟫_ℂ = 0 := by
  have hT' := lateCountProducts_ordered d T hT
  have hS' := lateCountProducts_ordered e S hS
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_id] at hprice
  by_cases hrs : r ≤ s
  · rw [min_eq_left hrs] at hk
    have hlt : (r + ∑ i, d i) + ∑ i, e i < s := by omega
    rw [← (orderedEndProduct id S).adjoint_inner_right]
    exact lateCountProducts_inner p hv hlt
      (hS'.2 _ _ (hT'.1 _ _ (inject_finiteCount p hu)))
  · rw [min_eq_right (le_of_not_ge hrs)] at hk
    have hlt : (s + ∑ i, e i) + ∑ i, d i < r := by omega
    have hz := lateCountProducts_inner p hu hlt
      (hT'.2 _ _ (hS'.1 _ _ (inject_finiteCount p hv)))
    rw [← (orderedEndProduct id T).adjoint_inner_left, ← inner_conj_symm, hz, map_zero]

end QG.Scalar.Scattering
