import QG.Scalar.Measurements.Area.Exterior.AreaExteriorCommonInverse
import QG.Scalar.Measurements.Area.Exterior.AreaExteriorHighMoment
import QG.Scalar.Measurements.NullFaces.Flux.PatchProfile

/-! The exterior representative and high moments on the same corrected profile. -/

noncomputable section
open MeasureTheory Set QG.Boson QG.ScalarModel QG.ScalarModel.Null QG.Canonical.Null

namespace QG.Scalar.Laboratory

open private smoothList_sub from QG.Scalar.Measurements.NullFaces.Flux.PatchProfile

private theorem smoothList_add {F G : Profile} {U : Set ℝ}
    (hF : smoothList F U) (hG : smoothList G U) : smoothList (F + G) U := by
  obtain ⟨⟨K, hK, hKU, hKG⟩, hGs, hGfin⟩ := hG
  have hNeg : smoothList (-G) U := by
    refine ⟨⟨K, hK, hKU, fun j => ?_⟩, fun j n => (hGs j n).neg, fun n m => ?_⟩
    · simpa only [Pi.neg_apply, tsupport_neg] using hKG j
    · simpa only [Pi.neg_apply, iteratedDeriv_neg, neg_sq] using hGfin n m
  simpa only [sub_neg_eq_add] using smoothList_sub hF hNeg

/-- The same moment-corrected label leaves every expectation on the
original marked interval unchanged and has every angularly weighted
high-momentum moment of the selected radial order in the zonal readout. -/
theorem areaExteriorRepresentative_highMoments {c : Constants} {x : Realized c}
    {e : QG.Canonical.Background x} {H : Harmonics} {I J : Band}
    (w : Field x) (B : FlatInverse e H I) (Bplus : FlatInverse e H J) (S : Set Species)
    (hIJ : I.range ⊆ J.range)
    (hSame : ∀ F, smoothList F I.range → Bplus.test F =ᵐ[volume] B.test F)
    {a b : ℝ} (ha : I.B ≤ a) (hab : a < b) (hBand : Ioo a b ⊆ J.range)
    (n : ℕ) {Y : Profile} (hY : smoothList Y I.range) :
    ∃ G : Profile, smoothList G (Ioo a b) ∧ smoothList (Y + G) (Icc I.A b) ∧
      (∀ m : ℕ, Summable fun j : ModeIndex => ((j.degree : ℝ)+1)^m *
        ∫ p in Ioi (1 : ℝ), p^(2*n+1) * ‖areaExteriorShapedZonal (Y + G) j p‖^2) ∧
      ∀ {L : ℝ}, 0 < L → ∀ A ∈ intervalAlgebra w B S L, ∀ v : x.H.E,
        ev (w.W (dilate L (Bplus.test (Y + G))) v) A = ev (w.W (dilate L (B.test Y)) v) A := by
  obtain ⟨G, hG, hMoment, hState⟩ :=
    areaExteriorRepresentative_of_commonInverse w B Bplus S hIJ hSame ha hab hBand n hY
  have hAB : I.A < I.B := by
    unfold Band.A Band.B
    linarith [I.inside.1]
  have hY' : smoothList Y (Icc I.A b) := by
    obtain ⟨K, hK, hKI, hKY⟩ := hY.1
    exact ⟨⟨K, hK, fun r hr => ⟨(hKI hr).1.le, (hKI hr).2.le.trans (ha.trans hab.le)⟩,
      hKY⟩, hY.2⟩
  have hG' : smoothList G (Icc I.A b) := by
    obtain ⟨K, hK, hKI, hKG⟩ := hG.1
    exact ⟨⟨K, hK, fun r hr => ⟨hAB.le.trans (ha.trans (hKI hr).1.le), (hKI hr).2.le⟩,
      hKG⟩, hG.2⟩
  have hSum := smoothList_add hY' hG'
  have hA : 0 < I.A := sub_pos.mpr I.inside.2
  exact ⟨G, hG, hSum, fun m => areaExteriorHighMoment_summable hA hSum n m hMoment, hState⟩

end QG.Scalar.Laboratory
