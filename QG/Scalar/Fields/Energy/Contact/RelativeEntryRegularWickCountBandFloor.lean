import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountPhysicalAverage

/-! A high active-band count forces a hard lower free-energy bound. -/

noncomputable section

open Filter MeasureTheory
open scoped Classical

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition

/-- Count the particles whose momenta belong to the active annulus. -/
def relativeEntry_countBandNumber (ann : Set Space3) (ha : MeasurableSet ann) : ShellObservable ℝ where
  value n k := ∑ i : Fin n, if k i ∈ ann then 1 else 0
  measurable _n := Finset.measurable_sum _ fun i _ =>
    measurable_const.ite ((measurable_pi_apply i) ha) measurable_const
  perm _n σ k := Equiv.sum_comp σ fun i => if k i ∈ ann then 1 else 0

theorem relativeEntry_countBand_energy {hbar e : ℝ} (hh : 0 ≤ hbar)
    {ann : Set Space3} (ha : MeasurableSet ann) (hAnn : ∀ k ∈ ann, e ≤ hbar * ‖k‖)
    {n : ℕ} (k : Shell n) :
    e * (relativeEntry_countBandNumber ann ha).value n k ≤ (freeTotal hbar k).1 := by
  rw [freeTotal_time]
  change e * (∑ i : Fin n, if k i ∈ ann then 1 else 0) ≤ _
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : k i ∈ ann
  · simpa [hi] using hAnn (k i) hi
  · simp [hi, mul_nonneg hh (norm_nonneg (k i))]

/-- Low energy and a sufficiently high active-band occupation are
disjoint events on the original Fock carrier. -/
theorem relativeEntry_countBand_zero_lowEnergy {H : Hilbert} (S : Sectors H)
    {hbar e floor count : ℝ} (hh : 0 ≤ hbar) (he : 0 ≤ e)
    {ann : Set Space3} (ha : MeasurableSet ann)
    (hAnn : ∀ k ∈ ann, e ≤ hbar * ‖k‖) (hFloor : floor ≤ e*count) :
    let P := ((relativeEntry_countBandNumber ann ha).spectral S).P (Set.Ici count)
    let Q := (S.fock hbar).energy.P (Set.Iio floor)
    P.comp Q = 0 := by
  intro P Q
  ext v
  simp only [ContinuousLinearMap.comp_apply, zero_apply]
  apply S.ext
  intro n
  let E := ShellObservable.charge hbar
  let N := relativeEntry_countBandNumber ann ha
  have hQ := E.spectral_event S (Prod.fst ⁻¹' Set.Iio floor)
    (measurable_fst measurableSet_Iio) n v
  filter_upwards [N.spectral_event S (Set.Ici count) measurableSet_Ici n (Q v), hQ,
    S.wave_smul n (0 : ℂ) v] with k h₁ h₂ h₃
  simp only [zero_smul] at h₃
  rw [h₃]
  change S.wave n (P (Q v)) k = 0
  rw [h₁]
  change (if count ≤ N.value n k then S.wave n (Q v) k else 0) = 0
  by_cases hn : count ≤ N.value n k
  · rw [ite_eq_left hn]
    have hge : floor ≤ (freeTotal hbar k).1 :=
      hFloor.trans ((mul_le_mul_of_nonneg_left hn he).trans
        (relativeEntry_countBand_energy hh ha hAnn k))
    exact h₂.trans (ite_eq_right (not_lt.mpr hge))
  · rw [ite_eq_right hn]

/-- A bounded cut-removal defect supported on the high band-count inputs keeps its hard
energy floor through both averages. -/
theorem relativeEntry_countBand_defect_averaged {H : Hilbert} (S : Sectors H)
    {hbar e floor count : ℝ} (hh : 0 ≤ hbar) (he : 0 ≤ e)
    {ann : Set Space3} (ha : MeasurableSet ann)
    (hAnn : ∀ k ∈ ann, e ≤ hbar * ‖k‖) (hFloor : floor ≤ e*count)
    (D : Op H) (hD : D.comp (((relativeEntry_countBandNumber ann ha).spectral S).P (Set.Ici count)) = D)
    (eWidth sWidth : ℝ) {ψ : ℝ → ℂ} (hψ : Integrable ψ) :
    (relativeEntry_countOrderedAverages (S.fock hbar).energy
      ((relativeEntry_countSquareEnergy hbar).spectral S) eWidth sWidth D hψ).comp
        ((S.fock hbar).energy.P (Set.Iio floor)) = 0 := by
  let E := (S.fock hbar).energy
  let SumSq := (relativeEntry_countSquareEnergy hbar).spectral S
  let P := ((relativeEntry_countBandNumber ann ha).spectral S).P (Set.Ici count)
  let Q := E.P (Set.Iio floor)
  have hi : D.comp Q = 0 := by
    calc
      D.comp Q = D.comp (P.comp Q) := by rw [← ContinuousLinearMap.comp_assoc, hD]
      _ = 0 := by rw [relativeEntry_countBand_zero_lowEnergy S hh he ha hAnn hFloor,
        ContinuousLinearMap.comp_zero]
  have hQ (t : ℝ) (v : H.E) : Q (E.bounded (wave t) v) = E.bounded (wave t) (Q v) := by
    unfold Q
    rw [← boundedInd E measurableSet_Iio, boundedMul E (indBB measurableSet_Iio) (waveBB t),
      boundedMul E (waveBB t) (indBB measurableSet_Iio), mul_comm]
  have hSq := relativeEntry_countEnergySquare_commutes (hbar := hbar) S
    (measurableSet_Iio (a := floor))
  have hZ := relativeEntry_countOrderedAverages_zero_block E SumSq eWidth sWidth
    (ContinuousLinearMap.id ℂ H.E) Q D hψ
    (fun _ _ _ _ => rfl) (fun A h => by rcases h with rfl | rfl; exacts [hQ, hSq])
    (by simpa only [ContinuousLinearMap.id_comp] using hi)
  simpa only [ContinuousLinearMap.id_comp] using hZ

end QG.Scalar.Fields
