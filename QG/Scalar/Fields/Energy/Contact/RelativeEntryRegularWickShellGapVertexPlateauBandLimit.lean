import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexPlateauBand

/-! The exact low-occupation comparison survives the norm sum and both spectral averages. -/

noncomputable section

open Set MeasureTheory
open scoped Classical

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition

/-- A norm sum of translated profile defects and its ordered average vanish
on the same low-band inputs and outputs. Both low-energy input floors also
hold for the averaged defect. -/
theorem wickVertexPlateauBandLimit {H : Hilbert} (S : Sectors H)
    {ħ e c : ℝ} (hħ : 0 ≤ ħ) (he : 0 ≤ e)
    {ann : Set Space3} (ha : MeasurableSet ann) (hAnn : ∀ k ∈ ann, e ≤ ħ * ‖k‖)
    (wE wSq : ℝ) {ψ : ℝ → ℂ} (hψ : Integrable ψ)
    {ι : Type*} {D : ι → Op H} {T : Op H} (hT : HasSum D T)
    (hD : let P := ((relativeEntry_countBandNumber ann ha).spectral S).P (Iio c)
      ∀ n, (D n).comp P = 0 ∧ P.comp (D n) = 0) :
    let P := ((relativeEntry_countBandNumber ann ha).spectral S).P (Iio c)
    let E := (S.fock ħ).energy
    let Sq := (relativeEntry_countSquareEnergy ħ).spectral S
    let M := relativeEntry_countOrderedAverages E Sq wE wSq T hψ
    T.comp P = 0 ∧ P.comp T = 0 ∧ M.comp P = 0 ∧ P.comp M = 0 ∧
      M.comp (E.P (Iio (e*c))) = 0 ∧ M.comp (Sq.P (Iio (e^2*c))) = 0 := by
  intro P E Sq M
  let R := (ContinuousLinearMap.compL ℂ H.E H.E H.E).flip P
  let L := ContinuousLinearMap.compL ℂ H.E H.E H.E P
  have hZero : HasSum (fun _ : ι => (0 : Op H)) 0 := hasSum_zero
  have hR : T.comp P = 0 :=
    (hT.mapL R).unique (hZero.congr_fun fun n => (hD n).1)
  have hL : P.comp T = 0 :=
    (hT.mapL L).unique (hZero.congr_fun fun n => (hD n).2)
  let A := relativeEntry_countBandNumber ann ha
  have hI : (A.spectral S).P univ = ContinuousLinearMap.id ℂ H.E := (A.spectral S).unit
  have hMR := relativeEntry_countPhysicalAverage_zero_block S ħ wE wSq A A
    MeasurableSet.univ (measurableSet_Iio (a := c)) T hψ
    (by rw [hI, ContinuousLinearMap.id_comp]; exact hR)
  rw [hI, ContinuousLinearMap.id_comp] at hMR
  have hML := relativeEntry_countPhysicalAverage_zero_block S ħ wE wSq A A
    (measurableSet_Iio (a := c)) MeasurableSet.univ T hψ
    (by rw [hI, ContinuousLinearMap.comp_id]; exact hL)
  rw [hI, ContinuousLinearMap.comp_id] at hML
  exact ⟨hR, hL, hMR, hML, relativeEntry_countBand_defect_twoFloors S hħ he ha hAnn T hR wE wSq hψ⟩

end QG.Scalar.Fields
