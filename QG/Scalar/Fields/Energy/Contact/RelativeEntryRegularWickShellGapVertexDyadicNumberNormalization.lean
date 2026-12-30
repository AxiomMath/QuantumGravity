import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicEnergyNormalization
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicProjectedNumberBand

/-! The native number sectors and the normalized physical half-count. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical InnerProductSpace Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition
open private countNumberSector from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountNumberBlock

/-- The exact number sectors exhaust the Fock norm strongly. -/
theorem wickVertexDyadic_numberSector_sum {H : Hilbert} (S : Sectors H) (v : H.E) :
    HasSum (fun n => countNumberSector S n v) v := by
  let N := ShellObservable.number.spectral S
  let A (n : ℕ) : Set ℝ := {(n : ℝ)}
  have hA (n : ℕ) : MeasurableSet (A n) := measurableSet_singleton _
  have hDis : Pairwise (fun m n => Disjoint (A m) (A n)) :=
    fun _ _ h => Set.disjoint_singleton.mpr fun he => h (Nat.cast_injective he)
  have hFull : N.P (⋃ n, A n) v = v := by
    apply S.ext
    intro n
    filter_upwards [ShellObservable.number.spectral_event S _ (MeasurableSet.iUnion hA) n v]
      with k hk
    have hn : (n : ℝ) ∈ ⋃ j, A j := mem_iUnion.mpr ⟨n, rfl⟩
    exact hk.trans (ite_eq_left hn)
  change HasSum (fun n => N.P (A n) v) v
  simpa only [hFull] using N.add A hA hDis v

/-- The normalized half-count for the number power weights. -/
def wickVertexDyadic_numberWeight {H : Hilbert} (S : Sectors H) (r ℓ : ℝ) : Op H :=
  ((wickVertexDyadic_countAndCharge r ℓ {
    value := fun n _ => 1+(n : ℝ)
    measurable := fun _ => measurable_const
    perm := fun _ _ _ => rfl }).spectral S).bounded
      (wickVertexDyadic_overlapSymbol (1/ℓ))

private theorem wickVertexDyadic_numberReturn_scalar {e ℓ t a : ℝ} {n : ℕ}
    (he : 0 < e) (hℓ : 1 ≤ ℓ) (ha : 0 ≤ a) (haN : a ≤ n) (ht : e*a ≤ t)
    {D : ℝ} (hD : t ≤ D) :
    wickVertexDyadic_annularWeightSymbol (D/e) a =
      ((Real.sqrt (ℓ*(1+(n : ℝ))) : ℝ) : ℂ) *
        wickVertexDyadic_overlapSymbol (1/ℓ) (a,1+(n : ℝ)) := by
  have hℓ₀ : 0 < ℓ := zero_lt_one.trans_le hℓ
  have haD : a ≤ D/e := (le_div_iff₀ he).mpr (by rw [mul_comm]; exact ht.trans hD)
  have hx : 0 ≤ 1/ℓ*a/(1+(n : ℝ)) := by positivity
  have hxHi : 1/ℓ*a/(1+(n : ℝ)) ≤ 288 := by
    have h₁ : (1/ℓ)*a ≤ a := by
      refine mul_le_of_le_one_left ha ?_
      exact (div_le_iff₀ hℓ₀).mpr (by simpa using hℓ)
    apply (div_le_iff₀ (by positivity : 0 < 1+(n : ℝ))).mpr
    linarith [Nat.cast_nonneg (α := ℝ) n]
  simp only [wickVertexDyadic_annularWeightSymbol, wickVertexDyadic_overlapSymbol,
    max_eq_right ha, min_eq_right haD, max_eq_right hx, min_eq_right hxHi, ← Complex.ofReal_mul]
  congr 1
  rw [← Real.sqrt_mul (by positivity)]
  congr 1
  field_simp

/-- On the exact number sector, restoring the native half-count costs
only the square root of stage length times one plus the occupation. -/
theorem wickVertexDyadic_numberWeight_on_sector {H : Hilbert} (S : Sectors H)
    {ħ r ℓ D : ℝ} (hħ : 0 < ħ) (hr : 0 < r) (hℓ : 1 ≤ ℓ)
    (n : ℕ) (u : H.E) :
    let P := countNumberSector S n
    ‖wickVertexDyadic_clippedCountWeight S ħ r ℓ D (P u)‖ ≤
      Real.sqrt (ℓ*(1+(n : ℝ))) * ‖wickVertexDyadic_numberWeight S r ℓ (P u)‖ := by
  intro P
  have hℓ₀ : 0 < ℓ := zero_lt_one.trans_le hℓ
  let e := ħ/(24*r*ℓ)
  have he : 0 < e := by dsimp [e]; positivity
  let Q := (S.fock ħ).energy.P (Iic D)
  let Y := wickVertexDyadic_numberWeight S r ℓ
  let A := relativeEntry_countBandNumber (wickVertexDyadic_annulus r ℓ)
    (wickVertexDyadic_annulus_measurable _ _)
  let G := wickVertexDyadic_countAndCharge r ℓ {
    value := fun n _ => 1+(n : ℝ)
    measurable := fun _ => measurable_const
    perm := fun _ _ _ => rfl }
  let g := wickVertexDyadic_overlapSymbol (1/ℓ)
  let b := ((Real.sqrt (ℓ*(1+(n : ℝ))) : ℝ) : ℂ)
  have hEq : wickVertexDyadic_clippedCountWeight S ħ r ℓ D (P u) = b • Y (Q (P u)) := by
    let v := Q (P u)
    change (A.spectral S).bounded (wickVertexDyadic_annularWeightSymbol (D/e)) v = b • Y v
    apply S.ext
    intro m
    have hClip := (ShellObservable.charge ħ).spectral_event S (Prod.fst ⁻¹' Iic D)
      (measurable_fst measurableSet_Iic) m (P u)
    filter_upwards [A.spectral_bounded S (wickVertexDyadic_annularWeightSymbol_borel _) m v,
      G.spectral_bounded S (wickVertexDyadic_overlapSymbol_borel _) m v, S.wave_smul m b (Y v),
      hClip, ShellObservable.number.spectral_event S ({(n : ℝ)} : Set ℝ)
        (measurableSet_singleton _) m u] with k hA hG hSm hQ hP
    change S.wave m (Y v) k = g (A.value m k,1+(m : ℝ)) • S.wave m v k at hG
    change S.wave m v k = if (freeTotal ħ k).1 ≤ D then S.wave m (P u) k else 0 at hQ
    change S.wave m (P u) k = if (m : ℝ) ∈ ({(n : ℝ)} : Set ℝ) then S.wave m u k else 0 at hP
    rw [hA, hSm, Pi.smul_apply, hG, smul_smul]
    by_cases hD : (freeTotal ħ k).1 ≤ D
    · by_cases hmn : m = n
      · subst m
        have ha₀ : 0 ≤ A.value n k := by
          simp only [A, relativeEntry_countBandNumber]
          exact Finset.sum_nonneg fun _ _ => by split <;> norm_num
        have haN : A.value n k ≤ (n : ℝ) := by
          simp only [A, relativeEntry_countBandNumber]
          calc
            _ ≤ ∑ _ : Fin n, (1 : ℝ) := Finset.sum_le_sum fun _ _ => by split <;> norm_num
            _ = _ := by simp
        have ht : e*A.value n k ≤ (freeTotal ħ k).1 :=
          relativeEntry_countBand_energy hħ.le (wickVertexDyadic_annulus_measurable _ _) (by
            intro p hp
            simpa only [e, mul_one_div] using
              (mul_le_mul_of_nonneg_left hp.1 hħ.le)) k
        rw [wickVertexDyadic_numberReturn_scalar he hℓ ha₀ haN ht hD]
      · have hmn' : (m : ℝ) ∉ ({(n : ℝ)} : Set ℝ) := fun h =>
          hmn (Nat.cast_injective (Set.mem_singleton_iff.mp h))
        rw [hQ, ite_eq_left hD, hP, ite_eq_right hmn', smul_zero, smul_zero]
    · rw [hQ, ite_eq_right hD, smul_zero, smul_zero]
  have hComm : Y (Q (P u)) = Q (Y (P u)) := by
    unfold Q
    rw [← boundedInd (S.fock ħ).energy measurableSet_Iic]
    exact wickVertexDyadic_energyShell_commute S ħ G (wickVertexDyadic_overlapSymbol_borel _)
      (indBB measurableSet_Iic) _
  rw [hEq, hComm, norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_mul_of_nonneg_left ((fromSpectral (S.fock ħ).energy).toEvents.contract
    measurableSet_Iic _) (Real.sqrt_nonneg _)

end QG.Scalar.Fields
