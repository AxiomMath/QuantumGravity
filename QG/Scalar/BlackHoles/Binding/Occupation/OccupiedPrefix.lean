import QG.Scalar.BlackHoles.Binding.Receipts.Entrance
import QG.Registration.Complement

/-! Complete the ordered entrance columns within an infinite Hilbert multiplicity. -/

noncomputable section

open QG.ScalarModel Set Submodule
open scoped Classical InnerProductSpace

namespace QG.Scalar.Binding.OccupiedPrefix

open OrderedEntrance (Retained column count order prefixCount prefixSpan projected)

set_option maxHeartbeats 1000000

private theorem basis_exists {H : Hilbert} (hH : ¬FiniteDimensional ℂ H.E) {m : ℕ}
    (v : Fin m → H.E) (hv : Orthonormal ℂ v) :
    ∃ b : HilbertBasis ℕ ℂ H.E, ∀ i : Fin m, b i.val = v i := by
  let V : Set H.E := Set.range v
  let eV : Fin m ≃ V := Equiv.ofInjective v hv.linearIndependent.injective
  have hv' : Orthonormal ℂ ((↑) : V → H.E) := by
    have he : v ∘ eV.symm = ((↑) : V → H.E) :=
      funext fun u => congrArg Subtype.val (eV.apply_symm_apply u)
    rw [← he]
    exact hv.comp _ eV.symm.injective
  obtain ⟨W, B, hVW, hB⟩ := hv'.exists_hilbertBasis_extension
  let : Countable W := QG.Registration.countableBasisIndex B
  let : Infinite W := not_finite_iff_infinite.mp fun _ => by
    let := Fintype.ofFinite W
    exact hH B.toOrthonormalBasis.toBasis.finiteDimensional_of_finite
  let f : Fin m → W := fun i => ⟨v i, hVW (Set.mem_range_self i)⟩
  have hf : Function.Injective f := fun _ _ h => hv.linearIndependent.injective (congrArg Subtype.val h)
  let F : Set W := Set.range f
  let : Infinite (Fᶜ : Set W) := (Set.finite_range f).infinite_compl.to_subtype
  let eTail : ℕ ≃ (Fᶜ : Set W) := Classical.choice inferInstance
  let e : ℕ ≃ W := (finSumNatEquiv m).symm.trans
    ((Equiv.sumCongr (Equiv.ofInjective f hf) eTail).trans (Equiv.Set.sumCompl F))
  have hspan : ⊤ ≤ (Submodule.span ℂ (Set.range ((B : W → H.E) ∘ e))).topologicalClosure := by
    rw [e.surjective.range_comp, B.dense_span]
  let b := HilbertBasis.mk (B.orthonormal.comp e e.injective) hspan
  have hb : (b : ℕ → H.E) = (B : W → H.E) ∘ e := HilbertBasis.coe_mk _ _
  refine ⟨b, fun i => ?_⟩
  have he : e i.val = f i := by
    simp [e, F]
  exact (congrFun hb i.val).trans ((congrArg (fun j => B j) he).trans (congrFun hB (f i)))

variable {H : Hilbert} {n : ℕ} (raw : Fin n → H.E)

private theorem ordered_basis_exists (hH : ¬FiniteDimensional ℂ H.E) :
    ∃ b : HilbertBasis ℕ ℂ H.E, ∀ i : Fin (count ⊤ raw),
      b i.val = column ⊤ raw (order ⊤ raw i) :=
  basis_exists hH (fun i => column ⊤ raw (order ⊤ raw i))
    ((OrderedEntrance.orthonormal ⊤ raw).comp _ (order ⊤ raw).injective)

/-- A countable Hilbert basis extending the actual ordered nonzero entrance columns. -/
def basis (hH : ¬FiniteDimensional ℂ H.E) : HilbertBasis ℕ ℂ H.E :=
  (ordered_basis_exists raw hH).choose

theorem basis_apply (hH : ¬FiniteDimensional ℂ H.E) (i : Fin (count ⊤ raw)) :
    basis raw hH i.val = column ⊤ raw (order ⊤ raw i) :=
  (ordered_basis_exists raw hH).choose_spec i

private theorem order_symm_lt_prefixCount {k : ℕ} (z : Retained ⊤ raw) (hz : z.val.val < k) :
    ((order ⊤ raw).symm z).val < prefixCount ⊤ raw k := by
  let j := (order ⊤ raw).symm z
  let earlier : Fin (j.val + 1) → Fin (count ⊤ raw) := Fin.castLE (Nat.succ_le_of_lt j.isLt)
  let e (i : Fin (j.val + 1)) : {a : Retained ⊤ raw // a.val.val < k} := by
    refine ⟨order ⊤ raw (earlier i), ?_⟩
    have hi : earlier i ≤ j := Fin.le_def.mpr (Nat.le_of_lt_succ i.isLt)
    have hle : order ⊤ raw (earlier i) ≤ z := by
      simpa only [j, OrderIso.apply_symm_apply] using (order ⊤ raw).monotone hi
    exact lt_of_le_of_lt hle hz
  have he : Function.Injective e := by
    intro a b hab
    have hab' : order ⊤ raw (earlier a) = order ⊤ raw (earlier b) :=
      congrArg (fun z : {a : Retained ⊤ raw // a.val.val < k} => z.val) hab
    have hearly : earlier a = earlier b := (order ⊤ raw).injective hab'
    exact Fin.castLE_injective (Nat.succ_le_of_lt j.isLt) hearly
  exact Nat.lt_of_succ_le (by
    simpa only [Fintype.card_fin, prefixCount] using Fintype.card_le_of_injective e he)

/-- Every raw column in the first k positions is spanned by the first retained basis coordinates. -/
theorem raw_mem_span_prefix (hH : ¬FiniteDimensional ℂ H.E) (k : ℕ) (i : Fin n)
    (hi : i.val < k) :
    raw i ∈ Submodule.span ℂ ((basis raw hH : ℕ → H.E) '' Set.Iio (prefixCount ⊤ raw k)) := by
  have hproj : projected ⊤ raw i = raw i := Submodule.starProjection_eq_self_iff.mpr Submodule.mem_top
  have hraw : raw i ∈ prefixSpan ⊤ raw k := by
    rw [← hproj]
    exact Submodule.subset_span ⟨i, hi, rfl⟩
  rw [← OrderedEntrance.span_prefix] at hraw
  refine Submodule.span_mono ?_ hraw
  rintro _ ⟨z, hz, rfl⟩
  let j := (order ⊤ raw).symm z
  refine ⟨j.val, order_symm_lt_prefixCount raw z hz, ?_⟩
  rw [basis_apply, show order ⊤ raw j = z from (order ⊤ raw).apply_symm_apply z]

/-- The skip-zero prefix uses at most one basis coordinate per raw index. -/
theorem prefixCount_le (k : ℕ) : prefixCount ⊤ raw k ≤ k :=
  OrderedEntrance.prefixCount_le ⊤ raw k

end QG.Scalar.Binding.OccupiedPrefix
