import QG.Scalar.Measurements.Stations.Recovery.StationSurvivorNumber
import QG.Scalar.Measurements.Stations.Recovery.StationSurvivorFactor

/-! Bare letter matrix elements on selected ports and their complement. -/

noncomputable section
open scoped Classical InnerProductSpace ComplexConjugate BigOperators

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Shares QG.Recognition
open private survivorLetter from QG.Scalar.Measurements.Stations.Recovery.StationSurvivorNumber

set_option autoImplicit false

private def stationLetterIndexRestrict {ι ρ : Type} (e : ρ ↪ ι) :
    StationLetterIndex ι ≃ StationLetterIndex ρ × StationLetterIndex {j : ι // j ∉ Set.range e} :=
  (Equiv.piEquivPiSubtypeProd (fun j => j ∈ Set.range e) (fun _ => Fin 3)).trans
    (Equiv.prodCongr (Equiv.piCongrLeft' (fun _ : {j : ι // j ∈ Set.range e} => Fin 3)
      (Equiv.ofInjective e e.injective).symm) (Equiv.refl _))

private theorem stationLetterWeight_split {ι ρ : Type} [Fintype ι] [Fintype ρ]
    (e : ρ ↪ ι) (a : ℕ) (b : ι → Bit) (r : StationLetterIndex ι) :
    stationLetterWeight a b r =
      stationLetterWeight a (b ∘ e) (stationLetterIndexRestrict e r).1 *
      stationLetterWeight a (fun j : {j : ι // j ∉ Set.range e} => b j.val)
        (stationLetterIndexRestrict e r).2 := by
  let f (j : ι) : ℂ := (letterCoeff a (b j) (stationLetterNumber a r j) : ℂ)
  change (∏ j, f j) = (∏ i : ρ, f (e i)) * ∏ j : {j : ι // j ∉ Set.range e}, f j.val
  let : Fintype {j : ι // j ∈ Set.range e} := Subtype.fintype _
  rw [Fintype.prod_equiv (Equiv.ofInjective e e.injective) (fun i : ρ => f (e i))
    (fun j : {j : ι // j ∈ Set.range e} => f j.val) (fun _ => rfl)]
  exact (Fintype.prod_subtype_mul_prod_subtype (fun j => j ∈ Set.range e) f).symm

theorem stationLetterRestrict {ι ρ : Type} [Fintype ι] [Fintype ρ]
    (e : ρ ↪ ι) {a : ℕ} (ha : 0 < a) {H : Hilbert}
    (v w : (ι → ℕ) → H.E) (X : Op H) (D : Op (StationCountRegister (ρ → ℕ))) (z : ℂ)
    (h : ∀ p q, ⟪v p, X (w q)⟫_ℂ =
      if (stationNumberRestrict e p).2 = (stationNumberRestrict e q).2 then
        ⟪stationCountBasis _ (stationNumberRestrict e p).1,
          D (stationCountBasis _ (stationNumberRestrict e q).1)⟫_ℂ * z else 0)
    (b d : ι → Bit) :
    ⟪∑ r : StationLetterIndex ι, stationLetterWeight a b r • v (stationLetterNumber a r),
      X (∑ r : StationLetterIndex ι, stationLetterWeight a d r • w (stationLetterNumber a r))⟫_ℂ =
      if ∀ j : ι, j ∉ Set.range e → b j = d j then
        ⟪survivorLetter a (b ∘ e), D (survivorLetter a (d ∘ e))⟫_ℂ * z else 0 := by
  let R := {j : ι // j ∉ Set.range e}
  let : DecidableEq R := Classical.decEq R
  let E := stationLetterIndexRestrict e
  let B := stationLetterWeight a (b ∘ e)
  let C := stationLetterWeight a (d ∘ e)
  let U := stationLetterWeight a (fun j : R => b j.val)
  let V := stationLetterWeight a (fun j : R => d j.val)
  let M (p q : StationLetterIndex ρ) :=
    ⟪stationCountBasis _ (stationLetterNumber a p),
      D (stationCountBasis _ (stationLetterNumber a q))⟫_ℂ * z
  have hEntry (r s : StationLetterIndex ι) :
      ⟪v (stationLetterNumber a r), X (w (stationLetterNumber a s))⟫_ℂ =
        if (E r).2 = (E s).2 then M (E r).1 (E s).1 else 0 := by
    rw [h]
    have he : (stationNumberRestrict e (stationLetterNumber a r)).2 =
        (stationNumberRestrict e (stationLetterNumber a s)).2 ↔ (E r).2 = (E s).2 :=
      (stationLetterNumber_injective (ι := R) ha).eq_iff
    exact if_congr he rfl rfl
  have hWeight (r s : StationLetterIndex ι) :
      stationLetterWeight a d s *
        (conj (stationLetterWeight a b r) * ⟪v (stationLetterNumber a r), X (w (stationLetterNumber a s))⟫_ℂ) =
        if (E r).2 = (E s).2 then
          (C (E s).1 * (conj (B (E r).1) * M (E r).1 (E s).1)) *
            (conj (U (E r).2) * V (E s).2) else 0 := by
    rw [stationLetterWeight_split e a b r, stationLetterWeight_split e a d s, hEntry, map_mul]
    split
    · change (C (E s).1 * V (E s).2) *
        ((conj (B (E r).1) * conj (U (E r).2)) * M (E r).1 (E s).1) = _
      ac_rfl
    · simp
  have hSelected :
      (∑ p : StationLetterIndex ρ, ∑ q : StationLetterIndex ρ, C q * (conj (B p) * M p q)) =
        ⟪survivorLetter a (b ∘ e), D (survivorLetter a (d ∘ e))⟫_ℂ * z := by
    simp only [survivorLetter]
    rw [sum_inner]
    simp only [map_sum, map_smul, inner_sum, inner_smul_left, inner_smul_right,
      Finset.sum_mul, M, B, C, mul_assoc]
  have hOther :
      (∑ u : StationLetterIndex R, conj (U u) * V u) =
        if ∀ j : ι, j ∉ Set.range e → b j = d j then 1 else 0 := by
    calc
      _ = if (fun j : R => b j.val) = (fun j : R => d j.val) then 1 else 0 :=
        stationLetterWeight_gram (ι := R) ha (fun j => b j.val) (fun j => d j.val)
      _ = _ := if_congr (funext_iff.trans
        ⟨fun h j hj => h ⟨j, hj⟩, fun h j => h j.val j.property⟩) rfl rfl
  rw [sum_inner]
  simp only [map_sum, map_smul, inner_sum, inner_smul_left, inner_smul_right]
  simp_rw [hWeight]
  let T (r s : StationLetterIndex ρ × StationLetterIndex R) : ℂ :=
    if r.2 = s.2 then (C s.1 * (conj (B r.1) * M r.1 s.1)) * (conj (U r.2) * V s.2) else 0
  change (∑ r : StationLetterIndex ι, ∑ s : StationLetterIndex ι, T (E r) (E s)) = _
  have hReindex :
      (∑ r : StationLetterIndex ι, ∑ s : StationLetterIndex ι, T (E r) (E s)) =
        ∑ r : StationLetterIndex ρ × StationLetterIndex R,
          ∑ s : StationLetterIndex ρ × StationLetterIndex R, T r s := by
    refine Fintype.sum_equiv E _ _ (fun r => ?_)
    exact Equiv.sum_comp E (T (E r))
  rw [hReindex]
  simp only [Fintype.sum_prod_type, T]
  calc
    _ = ∑ p : StationLetterIndex ρ, ∑ q : StationLetterIndex ρ,
        (C q * (conj (B p) * M p q)) * ∑ u : StationLetterIndex R, conj (U u) * V u := by
      apply Finset.sum_congr rfl
      intro p _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro q _
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro u _
      rw [Finset.sum_eq_single u]
      · rw [ite_eq_left rfl]
      · intro j _ hj
        exact ite_eq_right (Ne.symm hj)
      · simp
    _ = _ := by
      simp_rw [← Finset.sum_mul]
      rw [hSelected, hOther]
      split <;> simp

end QG.Scalar.Measurements.Stations
