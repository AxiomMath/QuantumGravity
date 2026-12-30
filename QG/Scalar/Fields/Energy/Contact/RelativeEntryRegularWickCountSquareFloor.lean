import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountBandFloor

/-! The squared-energy floor of a high active-band occupation. -/

noncomputable section

open Filter MeasureTheory
open scoped Classical

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition

theorem relativeEntry_countBand_squareEnergy {hbar e : ℝ} (he : 0 ≤ e)
    {ann : Set Space3} (ha : MeasurableSet ann) (hAnn : ∀ k ∈ ann, e ≤ hbar * ‖k‖)
    {n : ℕ} (k : Shell n) :
    e^2 * (relativeEntry_countBandNumber ann ha).value n k ≤
      (relativeEntry_countSquareEnergy hbar).value n k := by
  change e^2 * (∑ i : Fin n, if k i ∈ ann then 1 else 0) ≤
    ∑ i : Fin n, (hbar * ‖k i‖)^2
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : k i ∈ ann
  · simpa [hi] using (pow_le_pow_left₀ he (hAnn (k i) hi) 2)
  · simp [hi, sq_nonneg]

/-- A high band-count compression is disjoint from the low squared-energy
event on the same completed Fock carrier. -/
theorem relativeEntry_countBand_zero_lowSquareEnergy {H : Hilbert} (S : Sectors H)
    {hbar e floor count : ℝ} (he : 0 ≤ e)
    {ann : Set Space3} (ha : MeasurableSet ann)
    (hAnn : ∀ k ∈ ann, e ≤ hbar * ‖k‖) (hFloor : floor ≤ e^2 * count) :
    let P := ((relativeEntry_countBandNumber ann ha).spectral S).P (Set.Ici count)
    let Q := ((relativeEntry_countSquareEnergy hbar).spectral S).P (Set.Iio floor)
    P.comp Q = 0 := by
  intro P Q
  ext v
  change P (Q v) = 0
  apply S.ext
  intro n
  let N := relativeEntry_countBandNumber ann ha
  let Sq := relativeEntry_countSquareEnergy hbar
  filter_upwards [N.spectral_event S (Set.Ici count) measurableSet_Ici n (Q v),
    Sq.spectral_event S (Set.Iio floor) measurableSet_Iio n v, S.wave_smul n (0 : ℂ) v]
    with k hP hQ h₀
  simp only [zero_smul] at h₀
  rw [h₀, hP, hQ]
  by_cases hn : count ≤ N.value n k
  · have hge : floor ≤ Sq.value n k :=
      hFloor.trans ((mul_le_mul_of_nonneg_left hn (sq_nonneg e)).trans
        (relativeEntry_countBand_squareEnergy he ha hAnn k))
    simp [Set.mem_Iio, not_lt.mpr hge]
  · simp [Set.mem_Ici, hn]

/-- The same squared-energy floor holds after the ordered physical averages. -/
theorem relativeEntry_countBand_defect_squareAveraged {H : Hilbert} (S : Sectors H)
    {hbar e floor count : ℝ} (he : 0 ≤ e)
    {ann : Set Space3} (ha : MeasurableSet ann)
    (hAnn : ∀ k ∈ ann, e ≤ hbar * ‖k‖) (hFloor : floor ≤ e^2 * count)
    (D : Op H) (hD : D.comp (((relativeEntry_countBandNumber ann ha).spectral S).P (Set.Ici count)) = D)
    (eWidth sWidth : ℝ) {ψ : ℝ → ℂ} (hψ : Integrable ψ) :
    (relativeEntry_countOrderedAverages (S.fock hbar).energy
      ((relativeEntry_countSquareEnergy hbar).spectral S) eWidth sWidth D hψ).comp
        (((relativeEntry_countSquareEnergy hbar).spectral S).P (Set.Iio floor)) = 0 := by
  let N := relativeEntry_countBandNumber ann ha
  let Sq := relativeEntry_countSquareEnergy hbar
  let P := (N.spectral S).P (Set.Ici count)
  let Q := (Sq.spectral S).P (Set.Iio floor)
  have hi : D.comp Q = 0 := by
    calc
      D.comp Q = D.comp (P.comp Q) := by rw [← ContinuousLinearMap.comp_assoc, hD]
      _ = 0 := by rw [relativeEntry_countBand_zero_lowSquareEnergy S he ha hAnn hFloor,
        ContinuousLinearMap.comp_zero]
  let I := relativeEntry_countBandNumber (∅ : Set Space3) MeasurableSet.empty
  have hI : (I.spectral S).P Set.univ = ContinuousLinearMap.id ℂ H.E := (I.spectral S).unit
  have h := relativeEntry_countPhysicalAverage_zero_block S hbar eWidth sWidth I Sq
    MeasurableSet.univ measurableSet_Iio D hψ
    (by rw [hI, ContinuousLinearMap.id_comp]; exact hi)
  rwa [hI, ContinuousLinearMap.id_comp] at h

/-- A defect that vanishes on low band counts retains both physical floors
through the two averages. The count hypothesis is the input conclusion
of the contact-block comparison. -/
theorem relativeEntry_countBand_defect_twoFloors {H : Hilbert} (S : Sectors H)
    {hbar e count : ℝ} (hh : 0 ≤ hbar) (he : 0 ≤ e)
    {ann : Set Space3} (ha : MeasurableSet ann) (hAnn : ∀ k ∈ ann, e ≤ hbar * ‖k‖)
    (D : Op H) (hLow : D.comp (((relativeEntry_countBandNumber ann ha).spectral S).P
      (Set.Iio count)) = 0)
    (eWidth sWidth : ℝ) {ψ : ℝ → ℂ} (hψ : Integrable ψ) :
    let E := (S.fock hbar).energy
    let Sq := (relativeEntry_countSquareEnergy hbar).spectral S
    let M := relativeEntry_countOrderedAverages E Sq eWidth sWidth D hψ
    M.comp (E.P (Set.Iio (e * count))) = 0 ∧
      M.comp (Sq.P (Set.Iio (e^2 * count))) = 0 := by
  intro E Sq M
  let N := (relativeEntry_countBandNumber ann ha).spectral S
  have hsplit (v : H.E) : N.P (Set.Ici count) v + N.P (Set.Iio count) v = v := by
    apply S.ext
    intro n
    let A := relativeEntry_countBandNumber ann ha
    filter_upwards [S.wave_add n (N.P (Set.Ici count) v) (N.P (Set.Iio count) v),
      A.spectral_event S (Set.Ici count) measurableSet_Ici n v,
      A.spectral_event S (Set.Iio count) measurableSet_Iio n v] with k hsum hHi hLo
    rw [hsum, Pi.add_apply, hHi, hLo]
    by_cases h : count ≤ A.value n k
    · simp [Set.mem_Ici, Set.mem_Iio, h, not_lt.mpr h]
    · simp [Set.mem_Ici, Set.mem_Iio, h, lt_of_not_ge h]
  have hHigh : D.comp (N.P (Set.Ici count)) = D := by
    ext v
    have hl := DFunLike.congr_fun hLow v
    change D (N.P (Set.Iio count) v) = 0 at hl
    have h := congrArg D (hsplit v)
    rw [map_add, hl, add_zero] at h
    exact h
  exact ⟨relativeEntry_countBand_defect_averaged S hh he ha hAnn le_rfl D hHigh eWidth sWidth hψ,
    relativeEntry_countBand_defect_squareAveraged S he ha hAnn le_rfl D hHigh eWidth sWidth hψ⟩

end QG.Scalar.Fields
