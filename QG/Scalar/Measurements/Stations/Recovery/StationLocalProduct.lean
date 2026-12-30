import QG.ScalarModel.WordArray
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.l2Space

/-! Matrix entries of an ordered product of band-local operators. -/

noncomputable section

open QG.ScalarModel
open scoped BigOperators Classical InnerProductSpace

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- When the band relations separate the basis labels, the product entry on
the chosen stock factors into the designated single-band entries. -/
theorem stationLocalProduct {s : ℕ} {α ι : Type} {H : Hilbert}
    (B : HilbertBasis ι ℂ H.E) (same : Fin s → ι → ι → Prop)
    (he : ∀ i, Equivalence (same i)) (hsep : ∀ a b, (∀ i, same i a b) → a = b)
    (e : (Fin s → α) → ι)
    (heq : ∀ i a b, same i (e a) (e b) ↔ a i = b i)
    (A : Fin s → Op H) (f : Fin s → α → α → ℂ)
    (hoff : ∀ i j, i ≠ j → ∀ a b, ¬ same j a b → ⟪B a,A i (B b)⟫_ℂ = 0)
    (hdiag : ∀ i a b, (∀ j, j ≠ i → a j = b j) →
      ⟪B (e a),A i (B (e b))⟫_ℂ = f i (a i) (b i)) :
    ∀ a b, ⟪B (e a),((Finset.univ : Finset (Fin s)).toList.map A).prod (B (e b))⟫_ℂ =
      ∏ i, f i (a i) (b i) := by
  have entry_mul (X Y : Op H) (u v : ι) :
      ⟪B u,(X * Y) (B v)⟫_ℂ = ∑' c, ⟪B u,X (B c)⟫_ℂ * ⟪B c,Y (B v)⟫_ℂ := by
    change ⟪B u,X (Y (B v))⟫_ℂ = _
    simpa only [ContinuousLinearMap.adjoint_inner_left] using
      (B.tsum_inner_mul_inner (X.adjoint (B u)) (Y (B v))).symm
  have off_list (l : List (Fin s)) (j : Fin s) (hj : j ∉ l)
      (u v : ι) (huv : ¬ same j u v) :
      ⟪B u,(l.map A).prod (B v)⟫_ℂ = 0 := by
    induction l generalizing u v with
    | nil =>
      have hne : u ≠ v := fun h => huv (h ▸ (he j).refl u)
      simpa only [List.map_nil, List.prod_nil, one_apply_eq_self] using
        B.orthonormal.inner_eq_zero hne
    | cons i l ih =>
      have hij : i ≠ j := fun h => hj (h ▸ List.mem_cons_self)
      have hjl : j ∉ l := fun h => hj (List.mem_cons_of_mem i h)
      rw [List.map_cons, List.prod_cons, entry_mul]
      calc
        _ = ∑' _ : ι, (0 : ℂ) := by
          apply tsum_congr
          intro c
          by_cases huc : same j u c
          · have hcv : ¬ same j c v := fun h => huv ((he j).trans huc h)
            rw [ih hjl c v hcv, mul_zero]
          · rw [hoff i j hij u c huc, zero_mul]
        _ = 0 := tsum_zero
  have list_entry (l : List (Fin s)) (hl : l.Nodup) (a b : Fin s → α)
      (hab : ∀ j, j ∉ l → a j = b j) :
      ⟪B (e a),(l.map A).prod (B (e b))⟫_ℂ = (l.map fun j => f j (a j) (b j)).prod := by
    induction l generalizing a b with
    | nil =>
      have h : a = b := funext fun j => hab j (by simp)
      subst b
      simp [inner_self_eq_norm_sq_to_K, B.orthonormal.norm_eq_one]
    | cons i l ih =>
      obtain ⟨hi, hl⟩ := List.nodup_cons.mp hl
      let d := Function.update a i (b i)
      have hdi : d i = b i := Function.update_self i (b i) a
      have hdj (j : Fin s) (hji : j ≠ i) : d j = a j :=
        Function.update_of_ne hji (b i) a
      have hdb (j : Fin s) (hjl : j ∉ l) : d j = b j := by
        by_cases hji : j = i
        · simpa only [hji] using hdi
        · exact (hdj j hji).trans (hab j (by simp [hji, hjl]))
      have hzero (c : ι) (hc : c ≠ e d) :
          ⟪B (e a),A i (B c)⟫_ℂ * ⟪B c,(l.map A).prod (B (e b))⟫_ℂ = 0 := by
        by_cases hcb : same i c (e b)
        · by_cases hac : ∀ j, j ≠ i → same j (e a) c
          · apply False.elim
            apply hc
            apply hsep
            intro j
            by_cases hji : j = i
            · subst j
              exact (he i).trans hcb ((heq i b d).mpr hdi.symm)
            · exact (he j).trans ((he j).symm (hac j hji))
                ((heq j a d).mpr (hdj j hji).symm)
          · push Not at hac
            obtain ⟨j, hji, hac⟩ := hac
            rw [hoff i j (Ne.symm hji) (e a) c hac, zero_mul]
        · rw [off_list l i hi c (e b) hcb, mul_zero]
      have htail : l.map (fun j => f j (d j) (b j)) = l.map (fun j => f j (a j) (b j)) := by
        apply List.map_congr_left
        intro j hj
        rw [hdj j (fun h => hi (h ▸ hj))]
      simp only [List.map_cons, List.prod_cons]
      rw [entry_mul, tsum_eq_single (e d) hzero,
        hdiag i a d (fun j hji => (hdj j hji).symm), hdi, ih hl d b hdb, htail]
  intro a b
  let l := (Finset.univ : Finset (Fin s)).toList
  simpa only [l, Finset.prod_map_toList] using
    list_entry l (Finset.nodup_toList _) a b (by simp [l])

end QG.Scalar.Measurements.Stations
