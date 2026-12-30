import QG.Scalar.BlackHoles.Binding.PrivateRegisters.PrivateColorful

/-! The centred simplex reduces the common compression to r n real
coordinates, including the one-axis case r = 0. -/

noncomputable section

namespace QG.Scalar.Binding.PrivateTverberg

variable {n r : ℕ}

/-- At a fixed original index take all r+1 centred-simplex choices
tensored with its n probability coordinates. -/
private def lift (x : Fin n → ℝ) (j : Fin (r+1)) :
    EuclideanSpace ℝ (Fin r × Fin n) :=
  WithLp.toLp 2 fun a => (if j = a.1.succ then x a.2 else 0) - (if j = 0 then x a.2 else 0)

private theorem sum_lift (x : Fin n → ℝ) : ∑ j : Fin (r+1), lift x j = 0 := by
  ext a
  let L := EuclideanSpace.proj (𝕜 := ℝ) a
  change L (∑ j : Fin (r+1), lift x j) = L 0
  rw [map_sum, map_zero]
  change (∑ j : Fin (r+1), ((if j = a.1.succ then x a.2 else 0) -
    (if j = 0 then x a.2 else 0))) = 0
  simp [Finset.sum_sub_distrib]

private theorem groups (x : Fin (r*n+1) → Fin n → ℝ)
    (f : Fin (r*n+1) → Fin (r+1)) (p : Fin (r*n+1) → ℝ)
    (h : ∑ i, p i • lift (x i) (f i) = 0) (j : Fin (r+1)) (k : Fin n) :
    ∑ i, (if f i = j then p i else 0) * x i k =
      ∑ i, (if f i = 0 then p i else 0) * x i k := by
  cases j using Fin.cases with
  | zero => rfl
  | succ j =>
    let L := EuclideanSpace.proj (𝕜 := ℝ) (j,k)
    have he := congrArg L h
    rw [map_zero, map_sum] at he
    simp only [map_smul, smul_eq_mul] at he
    change (∑ i, p i * ((if f i = j.succ then x i k else 0) -
      (if f i = 0 then x i k else 0))) = 0 at he
    simpa only [mul_sub, Finset.sum_sub_distrib, sub_eq_zero, ite_mul, mul_ite,
      mul_zero, zero_mul] using he

/-- The normalized weights on the disjoint groups have exactly equal
means for every effect. No inverse of a small individual entry is needed. -/
theorem disjoint_weights (x : Fin (r*n+1) → Fin n → ℝ)
    (hx : ∀ i, ∑ k, x i k = 1) :
    ∃ (w : Fin (r+1) → Fin (r*n+1) → ℝ) (m : Fin n → ℝ),
      (∀ j i, 0 ≤ w j i) ∧ (∀ j, ∑ i, w j i = 1) ∧
      (∀ j l, j ≠ l → ∀ i, w j i * w l i = 0) ∧
      ∀ j k, ∑ i, w j i * x i k = m k := by
  have hd : Module.finrank ℝ (EuclideanSpace ℝ (Fin r × Fin n)) < Fintype.card (Fin (r*n+1)) := by
    simp
  obtain ⟨f,p,hp,hs,h⟩ := PrivateColorful.select (fun i (j : Fin (r+1)) => lift (x i) j)
    hd (fun i => sum_lift _)
  let b (j : Fin (r+1)) (i : Fin (r*n+1)) := if f i = j then p i else 0
  let a := ∑ i, b 0 i
  have htot (j : Fin (r+1)) : ∑ i, b j i = a := by
    have he := congrArg (fun g : Fin n → ℝ => ∑ k, g k)
      (funext (groups x f p h j))
    change (∑ k, ∑ i, b j i * x i k) = ∑ k, ∑ i, b 0 i * x i k at he
    rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun k i => b 0 i * x i k)] at he
    simpa only [← Finset.mul_sum, hx, mul_one] using he
  have ha : 0 < a := by
    have ht : (∑ _j : Fin (r+1), a) = 1 := by
      calc
        _ = ∑ j, ∑ i, b j i := Finset.sum_congr rfl fun j _ => (htot j).symm
        _ = 1 := by rw [Finset.sum_comm]; simpa [b] using hs
    by_contra! hn
    exact (not_lt.mpr (Finset.sum_nonpos (fun _ _ => hn))) (ht ▸ zero_lt_one)
  refine ⟨fun j i => a⁻¹ * b j i, fun k => a⁻¹ * ∑ i, b 0 i * x i k, ?_, ?_, ?_, ?_⟩
  · intro j i
    exact mul_nonneg (inv_nonneg.mpr ha.le) (ite_nonneg (hp i) le_rfl)
  · intro j
    rw [← Finset.mul_sum, htot, inv_mul_cancel₀ ha.ne']
  · intro j l hj i
    by_cases hi : f i = j
    · simp [b,hi,hj]
    · simp [b,hi]
  · intro j k
    simp_rw [mul_assoc, ← Finset.mul_sum]
    exact congrArg (a⁻¹ * ·) (groups x f p h j k)

end QG.Scalar.Binding.PrivateTverberg
