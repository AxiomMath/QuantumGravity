import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountBandFloor
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountPhysical

/-! Annihilating a mode supported in the active band lowers its count by one. -/

noncomputable section

open MeasureTheory
open scoped Classical ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel Boson Removal Recognition

open private countContract_ae from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountContract
open private countAnnihilation_other countOneMode countOneMode_preserving
  from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountPhysical

private theorem countBandNumber_join {ann : Set Space3} (ha : MeasurableSet ann)
    {n : ℕ} (a : Modes 1) (x : Modes n) (ham : a.1 0 ∈ ann) :
    (relativeEntry_countBandNumber ann ha).value (1+n) (join a x).1 =
      1 + (relativeEntry_countBandNumber ann ha).value n x.1 := by
  simp only [relativeEntry_countBandNumber, join, Fin.sum_univ_add,
    Fin.append_left, Fin.append_right, Fin.sum_univ_one, ham, ite_true]

/-- The exact covariance of the physical annihilation block with band-count
events. This uses the original completed sectors, with arbitrary spectators. -/
theorem relativeEntry_countAnnihilation_band_event {H : Hilbert} (S : Sectors H)
    {ann : Set Space3} (ha : MeasurableSet ann) (n : ℕ) {K : Modes 1 → ℂ}
    (hK : MemLp K 2 (dm 1)) (hsupp : ∀ᵐ a ∂dm 1, a.1 0 ∉ ann → K a = 0)
    {A : Set ℝ} (hA : MeasurableSet A) :
    let N := (relativeEntry_countBandNumber ann ha).spectral S
    (relativeEntry_countAnnihilation S n hK).comp (N.P A) =
      (N.P ((fun s : ℝ => 1+s) ⁻¹' A)).comp (relativeEntry_countAnnihilation S n hK) := by
  intro N
  let P := N.P A
  let B := (fun s : ℝ => 1+s) ⁻¹' A
  have hB : MeasurableSet B := (measurable_const.add measurable_id) hA
  let Q := N.P B
  let L := relativeEntry_countAnnihilation S n hK
  ext v
  change L (P v) = Q (L v)
  apply S.ext
  intro m
  let N₀ := relativeEntry_countBandNumber ann ha
  have hQ := N₀.spectral_event S B hB m (L v)
  by_cases hmn : m = n
  · subst m
    have hP := N₀.spectral_event S A hA (1+n) v
    have hj := countContract_ae (P := fun (a : Modes 1) (x : Modes n) =>
      S.wave (1+n) (P v) (join a x).1 (join a x).2 =
        (if N₀.value (1+n) (join a x).1 ∈ A then S.wave (1+n) v (join a x).1
          else 0) (join a x).2)
      (ae_join (d := 1) (n := n) hP)
    filter_upwards [hQ, hj, relativeEntry_countAnnihilation_wave S n hK (P v),
      relativeEntry_countAnnihilation_wave S n hK v] with q hq hj hl hr
    rw [hl, hq, hr]
    funext p
    change (∫ a, K a * raw (S.wave (1+n) (P v)) a (q,p) ∂dm 1) =
      (if N₀.value n q ∈ B then relativeEntry_countContract K (S.wave (1+n) v) q else 0) p
    by_cases hqB : N₀.value n q ∈ B
    · rw [ite_eq_left hqB]
      apply integral_congr_ae
      filter_upwards [hj p, hsupp] with a hja hs
      by_cases ham : a.1 0 ∈ ann
      · have hjoin : N₀.value (1+n) (join a (q,p)).1 ∈ A := by
          rw [countBandNumber_join ha a (q,p) ham]
          exact hqB
        rw [ite_eq_left hjoin] at hja
        simp only [raw, hja]
      · simp [hs ham]
    · rw [ite_eq_right hqB, Pi.zero_apply, ← integral_zero (μ := dm 1) (G := ℂ)]
      apply integral_congr_ae
      filter_upwards [hj p, hsupp] with a hja hs
      by_cases ham : a.1 0 ∈ ann
      · have hjoin : N₀.value (1+n) (join a (q,p)).1 ∉ A := by
          rw [countBandNumber_join ha a (q,p) ham]
          exact hqB
        rw [ite_eq_right hjoin] at hja
        simp [raw, hja]
      · simp [hs ham]
  · filter_upwards [hQ, countAnnihilation_other S n m hmn hK (P v),
      countAnnihilation_other S n m hmn hK v] with q hq hl hr
    rw [hl, hq, hr]
    change (0 : Spins m → ℂ) = if N₀.value m q ∈ B then 0 else 0
    rw [ite_self]

/-- The phase of a physical translate preserves the band's support. -/
theorem relativeEntry_countProbe_band_support {ann : Set Space3} {f : Amp}
    (hf : ∀ᵐ k ∂volume, k ∉ ann → f k = 0) (b : Space3) :
    ∀ᵐ a ∂dm 1, a.1 0 ∉ ann → relativeEntry_countProbe f b a = 0 := by
  let P (a : Modes 1) := a.1 0 ∉ ann → relativeEntry_countProbe f b a = 0
  have h : ∀ᵐ a ∂(volume.prod (Measure.count : Measure (Spins 1))), P (countOneMode a) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hf]
      with a ha
    intro han
    change a.1 ∉ ann at han
    change _ * conj (f a.1 (a.2 0)) = 0
    rw [ha han]
    simp
  filter_upwards [(countOneMode_preserving.symm _).quasiMeasurePreserving.ae h] with a ha
  simpa only [MeasurableEquiv.apply_symm_apply] using ha

/-- The adjoint creator has the reverse covariance, with the same count shift. -/
theorem relativeEntry_countCreation_band_event {H : Hilbert} (S : Sectors H)
    {ann : Set Space3} (ha : MeasurableSet ann) (n : ℕ) {K : Modes 1 → ℂ}
    (hK : MemLp K 2 (dm 1)) (hsupp : ∀ᵐ a ∂dm 1, a.1 0 ∉ ann → K a = 0)
    {A : Set ℝ} (hA : MeasurableSet A) :
    let N := (relativeEntry_countBandNumber ann ha).spectral S
    (N.P A).comp (relativeEntry_countAnnihilation S n hK).adjoint =
      (relativeEntry_countAnnihilation S n hK).adjoint.comp
        (N.P ((fun s : ℝ => 1+s) ⁻¹' A)) := by
  intro N
  let B := (fun s : ℝ => 1+s) ⁻¹' A
  have hB : MeasurableSet B := (measurable_const.add measurable_id) hA
  let L := relativeEntry_countAnnihilation S n hK
  have hl : L.comp (N.P A) = (N.P B).comp L :=
    relativeEntry_countAnnihilation_band_event S ha n hK hsupp hA
  have hadj := congrArg ContinuousLinearMap.adjoint hl
  simpa only [ContinuousLinearMap.adjoint_comp, (N.symm A hA).adjoint_eq,
    (N.symm B hB).adjoint_eq] using hadj

end QG.Scalar.Fields
