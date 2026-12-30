import QG.Scalar.Fields.Returns.Closing.RareReturnOuterVisibleProjection
import QG.Scalar.Fields.Returns.Closing.RareReturnOuterLowCount

/-! The visible and total count guards in the outer generator give zero
on the first five Fock sectors, including arbitrarily high energies. -/

noncomputable section

open Set MeasureTheory ContinuousLinearMap

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Scattering QG.Spectral

variable {c : Constants} {x : Realized c}

private theorem outer_highCount_zero {v : x.H.E} (hv : finiteCount x 4 v) :
    x.F.number.P (Ici 5) v = 0 := by
  change x.F.number.P (Iic 4) v = v at hv
  calc
    x.F.number.P (Ici 5) v = (x.F.number.P (Ici 5) * x.F.number.P (Iic 4)) v := by
      change _ = x.F.number.P (Ici 5) (x.F.number.P (Iic 4) v)
      rw [hv]
    _ = x.F.number.P ∅ v := by
      have hEmpty : Ici (5 : ℝ) ∩ Iic 4 = ∅ := Set.eq_empty_iff_forall_notMem.mpr
        (fun n hn => by exact (by norm_num : (4 : ℝ) < 5).not_ge (hn.1.trans hn.2))
      rw [← x.F.number.inter _ _ measurableSet_Ici measurableSet_Iic, hEmpty]
    _ = 0 := (lawZero x.F.number MeasurableSet.empty v).mp measure_empty

private theorem outer_energy_multiplier_finiteCount {N : ℕ} {g : ℝ → ℂ}
    (hg : IsBoundedBorel g) {v : x.H.E} (hv : finiteCount x N v) :
    finiteCount x N (x.F.energy.bounded g v) := by
  refine (finiteCount_iff _ _).mpr fun n hn => ?_
  filter_upwards [fock_energy_bounded_wave x.F hg n v,
    (finiteCount_iff _ _).mp hv n hn] with k hk hvk
  rw [hk, hvk]
  simp

/-- The common hidden term requires at least five visible legs.
The physical shell projection imposing this condition is zero on
all vectors of total count at most four. -/
theorem rareReturn_outer_visible_count_zero (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    {ann : Set Space3} (ha : MeasurableSet ann) {v : x.H.E} (hv : finiteCount x 4 v) :
    ((relativeEntry_countBandNumber ann ha).spectral S).P (Ici 5) v = 0 := by
  classical
  let A := relativeEntry_countBandNumber ann ha
  apply S.ext
  intro n
  have hCut := A.spectral_event S (Ici 5) measurableSet_Ici n v
  have hZero := wave_zero S n
  by_cases hn : n ≤ 4
  · filter_upwards [hCut, hZero] with k hk hzk
    have hle : A.value n k ≤ (n : ℝ) := by
      change (∑ i : Fin n, if k i ∈ ann then (1 : ℝ) else 0) ≤ (n : ℝ)
      simpa using Finset.sum_le_sum
        (s := Finset.univ) (g := fun _ : Fin n => (1 : ℝ))
        (fun i _ => show (if k i ∈ ann then (1 : ℝ) else 0) ≤ 1 by split <;> norm_num)
    have hn' : (n : ℝ) ≤ 4 := by exact_mod_cast hn
    have hout : A.value n k ∉ Ici (5 : ℝ) := by
      have h := hle.trans hn'
      exact fun h5 => (by norm_num : (4 : ℝ) < 5).not_ge (h5.trans h)
    change S.wave n 0 k = 0 at hzk
    rw [hk, ite_eq_right hout, hzk]
  · have hV := (finiteCount_iff _ _).mp hv n (Nat.lt_of_not_ge hn)
    rw [hF] at hV
    filter_upwards [hCut, hZero, hV] with k hk hzk hvk
    change S.wave n v k = 0 at hvk
    change S.wave n 0 k = 0 at hzk
    rw [hk, hzk, hvk, ite_self]

/-- The literal common and polarized subtracted rows of
Volume I's outer generator vanish at count at most four. The common
term uses its own visible-band count and the subtracted right guard
uses total count. Free energy multipliers preserve this low sector. -/
theorem rareReturn_outer_guarded_count_rows_zero (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (common subtracted : Finset ℕ)
    (ann : ℕ → Set Space3) (hAnn : ∀ j, MeasurableSet (ann j))
    (D K T : ℕ → Op x.H) (χ χwide : ℕ → ℝ → ℂ)
    (hD : ∀ j ∈ common, (D j).comp
      (((relativeEntry_countBandNumber (ann j) (hAnn j)).spectral S).P (Ici 5)) = D j)
    (hT : ∀ j ∈ subtracted, (T j).comp (x.F.number.P (Ici 5)) = T j)
    (hχ : ∀ j ∈ subtracted, IsBoundedBorel (χ j) ∧ IsBoundedBorel (χwide j))
    {v : x.H.E} (hv : finiteCount x 4 v) :
    let E := x.F.energy
    ((∑ j ∈ common, D j (K j (D j v))) +
      ∑ j ∈ subtracted, (1/2 : ℂ) •
        (E.bounded (fun e => χ j e * χ j e) (T j (E.bounded (χwide j) v)) +
          E.bounded (χwide j) (T j (E.bounded (fun e => χ j e * χ j e) v)))) = 0 := by
  intro E
  have hCommon : (∑ j ∈ common, D j (K j (D j v))) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    have hDv : D j v = 0 := by
      rw [← DFunLike.congr_fun (hD j hj) v, ContinuousLinearMap.comp_apply,
        rareReturn_outer_visible_count_zero S hF (hAnn j) hv, map_zero]
    rw [hDv, map_zero, map_zero]
  have hSub : (∑ j ∈ subtracted, (1/2 : ℂ) •
      (E.bounded (fun e => χ j e * χ j e) (T j (E.bounded (χwide j) v)) +
        E.bounded (χwide j) (T j (E.bounded (fun e => χ j e * χ j e) v)))) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    obtain ⟨hNarrow, hWide⟩ := hχ j hj
    have hTerm {g : ℝ → ℂ} (hg : IsBoundedBorel g) : T j (E.bounded g v) = 0 := by
      rw [← DFunLike.congr_fun (hT j hj) (E.bounded g v), ContinuousLinearMap.comp_apply,
        outer_highCount_zero (outer_energy_multiplier_finiteCount hg hv), map_zero]
    have hSq : IsBoundedBorel (fun e => χ j e * χ j e) := bbMul hNarrow hNarrow
    rw [hTerm hWide, hTerm hSq, map_zero, map_zero, zero_add, smul_zero]
  rw [hCommon, hSub, zero_add]

end QG.Scalar.Fields
