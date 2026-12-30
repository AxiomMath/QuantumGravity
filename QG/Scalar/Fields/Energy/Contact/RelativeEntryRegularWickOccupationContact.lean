import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickOccupationSupport

/-! Physical contact blocks with a finite list of original Wick modes. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Oscillator

open private countMiddleTranslate from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountPhysicalContact

/-- For the original mode columns the contact comparison has the full
input and output count windows. Both low-energy exclusions persist after
averaging. Outer modes may coincide with the middle mode. -/
theorem relativeEntry_wickOccupation_contactFloors {H : Hilbert} (S : Sectors H)
    {hbar e₀ : ℝ} (hh : 0 < hbar) (he₀ : 0 ≤ e₀)
    {ann : Set Space3} (ha : MeasurableSet ann) (hAnn : ∀ k ∈ ann, e₀ ≤ hbar * ‖k‖)
    {d : ℕ} (e : Fin d → Amp) (he : ∀ i, Amplitude (e i))
    (ho : ∀ i j, pairAmp (e i) (e j) = if i = j then 1 else 0)
    (hs : ∀ i, ∀ᵐ k ∂volume, k ∉ ann → e i k = 0)
    (cap : ℕ) (i j k : Fin d) {F G : ℕ → ℝ} {threshold : ℝ}
    (hFG : ∀ a : ℕ, (a : ℝ) < threshold → F a = G a)
    (n m : ℕ) (B : (ℕ → ℝ) → Op H)
    (hB : ∀ J ∈ ({F,G} : Set (ℕ → ℝ)), ∀ u v,
      ⟪u, B J v⟫_ℂ = ∫ b,
        ⟪relativeEntry_countAnnihilation S n (relativeEntry_countProbe_memLp (he i) b) u,
          countMiddleTranslate S hbar
            (relativeEntry_countMiddle (relativeEntry_wickOccupationColumns S e he ho) cap j J) b
            (relativeEntry_countAnnihilation S m (relativeEntry_countProbe_memLp (he k) b) v)⟫_ℂ)
    (eWidth sWidth : ℝ) {ψ : ℝ → ℂ} (hψ : Integrable ψ) :
    let Q := ((relativeEntry_countBandNumber ann ha).spectral S).P (Set.Iio (threshold + 1))
    let D := B F - B G
    let E := (S.fock hbar).energy
    let Sq := (relativeEntry_countSquareEnergy hbar).spectral S
    let M := relativeEntry_countOrderedAverages E Sq eWidth sWidth D hψ
    D.comp Q = 0 ∧ Q.comp D = 0 ∧
      M.comp (E.P (Set.Iio (e₀ * (threshold + 1)))) = 0 ∧
      M.comp (Sq.P (Set.Iio (e₀^2 * (threshold + 1)))) = 0 := by
  intro Q D E Sq M
  have hD : D.comp Q = 0 ∧ Q.comp D = 0 :=
    relativeEntry_countPhysical_sub_lowBand S hh.ne' ha
      (relativeEntry_wickOccupationColumns S e he ho)
      (relativeEntry_wickOccupation_band_support S e he ho ha hs)
      cap j hFG n m (he i) (he k) (hs i) (hs k) B hB
  exact ⟨hD.1, hD.2,
    relativeEntry_countBand_defect_twoFloors S hh.le he₀ ha hAnn D hD.1 eWidth sWidth hψ⟩

end QG.Scalar.Fields
