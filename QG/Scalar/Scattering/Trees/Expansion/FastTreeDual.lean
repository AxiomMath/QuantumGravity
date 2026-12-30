import QG.Scalar.Scattering.Trees.Expansion.FastTreeL2

/-! Adjointness of the ordered split and join in the component shell pairing. -/

noncomputable section

open Filter MeasureTheory
open scoped ComplexConjugate

namespace QG.Scalar.Scattering

open ScalarModel

private theorem fastTreeSplit_summand_memLp {K : FastTreeKernel} (hK : FastTreeRegular K)
    {m : ℕ} {u : Sector (m+1)} (hu : FastTreeL2 u) (i : Spins (m+1)) (x y : Component) :
    MemLp (fun k : Shell (m+2) => K x y (i 0) (k 0,k 1) * u (fastTreeIncident k) i)
      2 volume := by
  classical
  let u' : Sector (m+1) := fun k j => if j 0 = i 0 then u k j else 0
  have hu' : FastTreeL2 u' := by
    intro j
    by_cases hj : j 0 = i 0
    · simpa [u', hj] using hu j
    · simp only [u', ite_eq_right hj]
      exact MemLp.zero
  refine (hK.split hu' (Fin.cons x (Fin.cons y (Fin.tail i)))).ae_eq (.of_forall fun k => ?_)
  simp only [fastTreeSplit, Fin.cons_zero, ← Fin.succ_zero_eq_one, Fin.cons_succ,
    Fin.tail_cons, u']
  rw [Finset.sum_eq_single (i 0)]
  · simp only [ite_true, Fin.cons_self_tail]
  · intro d _ hd
    simp only [ite_eq_right hd, mul_zero]
  · simp

/-- An individual split contribution to the shell pairing is integrable. -/
theorem FastTreeRegular.dual_split_integrable {K : FastTreeKernel} (hK : FastTreeRegular K)
    {m : ℕ} {u : Sector (m+1)} {v : Sector (m+2)} (hu : FastTreeL2 u) (hv : FastTreeL2 v)
    (i : Spins (m+1)) (x y : Component) :
    Integrable (fun k : Shell (m+2) => conj (v k (Fin.cons x (Fin.cons y (Fin.tail i)))) *
      (K x y (i 0) (k 0,k 1) * u (fastTreeIncident k) i)) := by
  exact (hv (Fin.cons x (Fin.cons y (Fin.tail i)))).star.integrable_mul
    (fastTreeSplit_summand_memLp hK hu i x y)

private theorem fastTreeDual_incident_daughters {m : ℕ} (k : Shell (m+1)) (p : Space3) :
    fastTreeIncident (fastTreeDaughters k p) = k := by
  have h := (fastTreeChart m).apply_symm_apply (k,p)
  rw [fastTreeChart_symm, fastTreeChart_apply] at h
  exact congrArg Prod.fst h

private theorem fastTreeDual_daughter_pair {m : ℕ} (k : Shell (m+1)) (p : Space3) :
    ((fastTreeDaughters k p) 0, (fastTreeDaughters k p) 1) = (p,k 0 - p) := rfl

/-- The fixed-spin pairing is jointly integrable in incident and daughter momenta. -/
theorem FastTreeRegular.dual_fibre_integrable {K : FastTreeKernel} (hK : FastTreeRegular K)
    {m : ℕ} {u : Sector (m+1)} {v : Sector (m+2)} (hu : FastTreeL2 u) (hv : FastTreeL2 v)
    (i : Spins (m+1)) (x y : Component) :
    Integrable (fun q : Shell (m+1) × Space3 =>
      conj (v (fastTreeDaughters q.1 q.2) (Fin.cons x (Fin.cons y (Fin.tail i)))) *
        (K x y (i 0) (q.2,q.1 0 - q.2) * u q.1 i))
      ((volume : Measure (Shell (m+1))).prod volume) := by
  rw [← Measure.volume_eq_prod]
  have h := ((fastTreeChart_preserving m).symm (fastTreeChart m)).integrable_comp_of_integrable
    (hK.dual_split_integrable hu hv i x y)
  simpa only [Function.comp_def, fastTreeChart_symm, fastTreeDual_incident_daughters,
    fastTreeDual_daughter_pair] using h

private theorem fastTreeDual_fibre {K : FastTreeKernel}
    {m : ℕ} (u : Sector (m+1)) (v : Sector (m+2)) (i : Spins (m+1))
    (x y : Component) (k : Shell (m+1)) :
    (∫ p : Space3, conj (v (fastTreeDaughters k p) (Fin.cons x (Fin.cons y (Fin.tail i)))) *
      (K x y (i 0) (p,k 0 - p) * u k i)) =
    conj (∫ p : Space3, conj (K x y (i 0) (p,k 0 - p)) *
      v (fastTreeDaughters k p) (Fin.cons x (Fin.cons y (Fin.tail i)))) * u k i := by
  rw [← integral_conj, ← integral_mul_const]
  apply integral_congr_ae
  exact .of_forall fun p => by simp only [map_mul, RCLike.conj_conj]; ring

/-- Each individual join contribution to the incident shell pairing is integrable. -/
theorem FastTreeRegular.dual_join_integrable {K : FastTreeKernel} (hK : FastTreeRegular K)
    {m : ℕ} {u : Sector (m+1)} {v : Sector (m+2)} (hu : FastTreeL2 u) (hv : FastTreeL2 v)
    (i : Spins (m+1)) (x y : Component) :
    Integrable (fun k : Shell (m+1) =>
      conj (∫ p : Space3, conj (K x y (i 0) (p,k 0 - p)) *
        v (fastTreeDaughters k p) (Fin.cons x (Fin.cons y (Fin.tail i)))) * u k i) :=
  (hK.dual_fibre_integrable hu hv i x y).integral_prod_left.congr
    (.of_forall (fastTreeDual_fibre (K := K) u v i x y))

/-- Fubini gives the adjoint identity at fixed parent, daughter, and spectator spins. -/
theorem FastTreeRegular.dual_summand {K : FastTreeKernel} (hK : FastTreeRegular K)
    {m : ℕ} {u : Sector (m+1)} {v : Sector (m+2)} (hu : FastTreeL2 u) (hv : FastTreeL2 v)
    (i : Spins (m+1)) (x y : Component) :
    (∫ k : Shell (m+2), conj (v k (Fin.cons x (Fin.cons y (Fin.tail i)))) *
      (K x y (i 0) (k 0,k 1) * u (fastTreeIncident k) i)) =
    ∫ k : Shell (m+1),
      conj (∫ p : Space3, conj (K x y (i 0) (p,k 0 - p)) *
        v (fastTreeDaughters k p) (Fin.cons x (Fin.cons y (Fin.tail i)))) * u k i := by
  let A (k : Shell (m+2)) := conj (v k (Fin.cons x (Fin.cons y (Fin.tail i)))) *
    (K x y (i 0) (k 0,k 1) * u (fastTreeIncident k) i)
  change (∫ k, A k) = _
  rw [← ((fastTreeChart_preserving m).symm (fastTreeChart m)).integral_comp' A,
    Measure.volume_eq_prod]
  simp only [A, fastTreeChart_symm, fastTreeDual_incident_daughters, fastTreeDual_daughter_pair]
  rw [integral_prod _ (hK.dual_fibre_integrable hu hv i x y)]
  exact integral_congr_ae (.of_forall (fastTreeDual_fibre (K := K) u v i x y))

private theorem fastTreeDual_spin_cons {m : ℕ} (a : Spins (m+2)) :
    Fin.cons (a 0) (Fin.cons (a 1) (Fin.tail (Fin.tail a))) = a := by
  change Fin.cons (a 0) (Fin.cons ((Fin.tail a) 0) (Fin.tail (Fin.tail a))) = a
  rw [Fin.cons_self_tail, Fin.cons_self_tail]

private theorem fastTreeDual_sum_cons {m : ℕ} (f : Spins (m+1) → ℂ) :
    (∑ a, f a) = ∑ x : Component, ∑ s : Spins m, f (Fin.cons x s) := by
  rw [← (Fin.consEquiv (fun _ : Fin (m+1) => Component)).sum_comp f,
    Fintype.sum_prod_type]
  rfl

private theorem fastTreeDual_sum {m : ℕ} (f : Spins (m+1) → Component → Component → ℂ) :
    (∑ a : Spins (m+2), ∑ d : Component,
      f (Fin.cons d (Fin.tail (Fin.tail a))) (a 0) (a 1)) =
    ∑ i : Spins (m+1), ∑ x : Component, ∑ y : Component, f i x y := by
  calc
    _ = ∑ x : Component, ∑ y : Component, ∑ s : Spins m, ∑ d : Component,
        f (Fin.cons d s) x y := by
      rw [fastTreeDual_sum_cons (m := m+1)]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [fastTreeDual_sum_cons (m := m)]
      simp only [Fin.cons_zero, Fin.tail_cons, ← Fin.succ_zero_eq_one, Fin.cons_succ]
    _ = ∑ x : Component, ∑ y : Component, ∑ i : Spins (m+1), f i x y := by
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      rw [fastTreeDual_sum_cons (m := m), Finset.sum_comm]
    _ = ∑ x : Component, ∑ i : Spins (m+1), ∑ y : Component, f i x y :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

private theorem fastTreeDual_integral_sum {T : Type*} [MeasurableSpace T] {μ : Measure T}
    {m : ℕ} (f : Spins (m+1) → Component → Component → T → ℂ)
    (hf : ∀ i x y, Integrable (f i x y) μ) :
    (∫ k, ∑ i, ∑ x, ∑ y, f i x y k ∂μ) = ∑ i, ∑ x, ∑ y, ∫ k, f i x y k ∂μ := by
  rw [integral_finsetSum _ (fun i _ =>
    integrable_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => hf i x y)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun x _ => integrable_finsetSum _ fun y _ => hf i x y)]
  exact Finset.sum_congr rfl fun x _ => integral_finsetSum _ (fun y _ => hf i x y)

/-- Joining the ordered daughter pair is adjoint to splitting the first slot. -/
theorem FastTreeRegular.dual {K : FastTreeKernel} (hK : FastTreeRegular K)
    {m : ℕ} {u : Sector (m+1)} {v : Sector (m+2)} (hu : FastTreeL2 u) (hv : FastTreeL2 v) :
    sectorInner v (fastTreeSplit K u) = sectorInner (fastTreeJoin K v) u := by
  let A (i : Spins (m+1)) (x y : Component) (k : Shell (m+2)) :=
    conj (v k (Fin.cons x (Fin.cons y (Fin.tail i)))) *
      (K x y (i 0) (k 0,k 1) * u (fastTreeIncident k) i)
  let B (i : Spins (m+1)) (x y : Component) (k : Shell (m+1)) :=
    conj (∫ p : Space3, conj (K x y (i 0) (p,k 0 - p)) *
      v (fastTreeDaughters k p) (Fin.cons x (Fin.cons y (Fin.tail i)))) * u k i
  calc
    sectorInner v (fastTreeSplit K u) = ∫ k, ∑ i, ∑ x, ∑ y, A i x y k := by
      unfold sectorInner
      apply integral_congr_ae
      refine .of_forall fun k => ?_
      simp only [fastTreeSplit, Finset.mul_sum]
      simpa only [A, Fin.cons_zero, Fin.tail_cons, Fin.cons_self_tail, fastTreeDual_spin_cons] using
        (fastTreeDual_sum fun i x y => A i x y k)
    _ = ∑ i, ∑ x, ∑ y, ∫ k, A i x y k :=
      fastTreeDual_integral_sum A (hK.dual_split_integrable hu hv)
    _ = ∑ i, ∑ x, ∑ y, ∫ k, B i x y k :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ =>
        Finset.sum_congr rfl fun y _ => hK.dual_summand hu hv i x y
    _ = ∫ k, ∑ i, ∑ x, ∑ y, B i x y k :=
      (fastTreeDual_integral_sum B (hK.dual_join_integrable hu hv)).symm
    _ = sectorInner (fastTreeJoin K v) u := by
      simp only [B, sectorInner, fastTreeJoin, map_sum, Finset.sum_mul]

end QG.Scalar.Scattering
