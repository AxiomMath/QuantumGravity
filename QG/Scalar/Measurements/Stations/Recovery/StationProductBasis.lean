import QG.Scalar.Measurements.Stations.Writing.StationBatteryCoordinates

/-! Product coordinates for a finite list of countable number spaces. -/

noncomputable section
open scoped Classical InnerProductSpace BigOperators

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Recognition QG.Spectral
open private pair_total_of_total from QG.Scalar.Laboratory.Paths.PathCoordinateJoin

set_option autoImplicit false

private theorem stationBasisOfTotal {H : Hilbert} {ι κ : Type}
    (v : ι → H.E) (hv : Orthonormal ℂ v) (ht : Total v) (f : κ ≃ ι) :
    ∃ V : HilbertBasis κ ℂ H.E, ∀ z, V z = v (f z) := by
  have hOrtho : Orthonormal ℂ (v ∘ f) := hv.comp f f.injective
  have hDense : (Submodule.span ℂ (Set.range (v ∘ f))).topologicalClosure = ⊤ := by
    rw [f.surjective.range_comp, ← Submodule.dense_iff_topologicalClosure_eq_top]
    exact (totalSpan _).mp ht
  exact ⟨HilbertBasis.mk hOrtho hDense.ge,
    fun z => congrFun (HilbertBasis.coe_mk hOrtho hDense.ge) z⟩

private theorem stationPairOrthonormal {H K L : Hilbert} {ι κ : Type} (J : Split H K L)
    (U : HilbertBasis ι ℂ H.E) (V : HilbertBasis κ ℂ K.E) :
    Orthonormal ℂ (fun p : ι × κ => J.pair (U p.1) (V p.2)) := by
  apply orthonormal_iff_ite.mpr
  intro p q
  rw [J.inner, orthonormal_iff_ite.mp U.orthonormal, orthonormal_iff_ite.mp V.orthonormal]
  by_cases h₁ : p.1 = q.1 <;> by_cases h₂ : p.2 = q.2 <;> simp [Prod.ext_iff,h₁,h₂]

theorem stationProductBasis {α β : Type} [Countable α] [Countable β]
    (B : HilbertBasis α ℂ (StationCountRegister β).E) (n : ℕ) :
    ∃ V : HilbertBasis (Fin n → α) ℂ (StationCountRegister (Fin n → β)).E,
      ∀ y z, ⟪stationCountBasis _ y, V z⟫_ℂ =
        ∏ j, ⟪stationCountBasis _ (y j), B (z j)⟫_ℂ := by
  induction n with
  | zero =>
    let S := stationCountBasis (Fin 0 → β)
    let f : (Fin 0 → α) ≃ (Fin 0 → β) := Equiv.ofUnique _ _
    obtain ⟨W,hW⟩ := stationBasisOfTotal (fun z => S z) S.orthonormal (basisTotal S) f
    refine ⟨W, fun y z => ?_⟩
    rw [hW, stationBasis_inner, Finset.univ_eq_empty, Finset.prod_empty,
      ite_eq_left (Subsingleton.elim y (f z))]
  | succ n ih =>
    obtain ⟨W,hW⟩ := ih
    let f := Fin.consEquiv (fun _ : Fin (n+1) => β)
    let g := (Fin.consEquiv (fun _ : Fin (n+1) => α)).symm
    let S := stationCountBasis β
    let R := stationCountBasis (Fin n → β)
    let J := stationBasisSplit S R (stationCountBasis (Fin (n+1) → β)) f
    let v (p : α × (Fin n → α)) := J.pair (B p.1) (W p.2)
    obtain ⟨V,hV⟩ := stationBasisOfTotal v (stationPairOrthonormal J B W)
      (pair_total_of_total J (basisTotal B) (basisTotal W)) g
    refine ⟨V, fun y z => ?_⟩
    have hy : J.pair (S (y 0)) (R (Fin.tail y)) = stationCountBasis _ y := by
      change J.pair (S (f.symm y).1) (R (f.symm y).2) = _
      rw [stationBasisSplit_pair, Prod.eta, f.apply_symm_apply]
    rw [← hy, hV]
    change ⟪J.pair (S (y 0)) (R (Fin.tail y)),J.pair (B (z 0)) (W (Fin.tail z))⟫_ℂ = _
    rw [J.inner, hW, Fin.prod_univ_succ]
    rfl

end QG.Scalar.Measurements.Stations
