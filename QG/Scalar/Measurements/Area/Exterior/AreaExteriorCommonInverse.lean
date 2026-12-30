import QG.Scalar.Measurements.Area.Exterior.AreaExteriorMomentProfile

/-! The enlarged signed inverse must agree at the original physical mark. -/

noncomputable section
open Filter MeasureTheory Set QG.Boson QG.Recognition QG.ScalarModel QG.ScalarModel.Null QG.Canonical.Null
open scoped ContDiff Topology

namespace QG.Scalar.Laboratory

open private field_eq_of_ampLp_eq from QG.Scalar.Measurements.Area.Modular.AreaFrameAction

private theorem smoothList_monoSupport {Y : Profile} {U V : Set ℝ}
    (hY : smoothList Y U) (hUV : U ⊆ V) : smoothList Y V := by
  obtain ⟨K, hK, hKU, hS⟩ := hY.1
  exact ⟨⟨K, hK, hKU.trans hUV, hS⟩, hY.2⟩

private theorem faceSigma_zero_disjoint {F G : Profile} {B : ℝ}
    (h : ∀ j, Disjoint (tsupport (F j)) (tsupport (G j))) : faceSigma B F G = 0 := by
  have hZero (j : ModeIndex) (r : ℝ) :
      F j r * deriv (G j) r - deriv (F j) r * G j r = 0 := by
    by_cases hr : r ∈ tsupport (F j)
    · have hG : r ∉ tsupport (G j) := fun hGr => Set.disjoint_left.mp (h j) hr hGr
      rw [image_eq_zero_of_notMem_tsupport hG,
        image_eq_zero_of_notMem_tsupport (fun h => hG (tsupport_deriv_subset h)), mul_zero, mul_zero,
        sub_zero]
    · rw [image_eq_zero_of_notMem_tsupport hr,
        image_eq_zero_of_notMem_tsupport (fun h => hr (tsupport_deriv_subset h)), zero_mul, zero_mul,
        sub_zero]
  simp only [faceSigma, hZero, intervalIntegral.integral_zero, tsum_zero, neg_zero]

/-- On a common inverse extending the original at the same mark, the
full angular moment correction gives a state representative on the
original physical algebra. Both tensor polarizations use the original
shape transform before inversion. -/
theorem areaExteriorRepresentative_of_commonInverse {c : Constants} {x : Realized c}
    {e : QG.Canonical.Background x} {H : Harmonics} {I J : Band}
    (w : Field x) (B : FlatInverse e H I) (Bplus : FlatInverse e H J) (S : Set Species)
    (hIJ : I.range ⊆ J.range)
    (hSame : ∀ F, smoothList F I.range → Bplus.test F =ᵐ[volume] B.test F)
    {a b : ℝ} (ha : I.B ≤ a) (hab : a < b) (hBand : Ioo a b ⊆ J.range)
    (n : ℕ) {Y : Profile} (hY : smoothList Y I.range) :
    ∃ G : Profile, smoothList G (Ioo a b) ∧
      (∀ j : ModeIndex, ∀ i : Fin n,
        (∫ r in Ioi 0, (r⁻¹) ^ (i.val + 1) * deriv ((Y + G) j) r) = 0) ∧
      ∀ {L : ℝ}, 0 < L → ∀ A ∈ intervalAlgebra w B S L, ∀ v : x.H.E,
        ev (w.W (dilate L (Bplus.test (Y + G))) v) A = ev (w.W (dilate L (B.test Y)) v) A := by
  obtain ⟨G, hG, hMoment⟩ := areaExteriorMoment_profile hY ha hab n
  have hGJ := smoothList_monoSupport hG hBand
  have hYJ := smoothList_monoSupport hY hIJ
  have hAmpY : Amplitude (B.test Y) := (B.finite Y hY).1
  have hAmpG : Amplitude (Bplus.test G) := (Bplus.finite G hGJ).1
  refine ⟨G, hG, hMoment, fun {L} hL A hA v => ?_⟩
  have hLin : Bplus.test (Y + G) =ᵐ[volume] B.test Y + Bplus.test G := by
    have h := Bplus.realLinear Y G hYJ hGJ 1
    filter_upwards [h, hSame Y hY] with k hk hk'
    have hK : Bplus.test (Y + G) k = Bplus.test Y k + Bplus.test G k := by
      simpa only [QG.Canonical.Null.FlatInverse.test, one_smul, Pi.add_apply] using hk
    exact hK.trans (congrArg (fun z => z + Bplus.test G k) hk')
  have hAmpSum := amplitude_add hAmpY hAmpG
  have hAmpNew : Amplitude (Bplus.test (Y + G)) :=
    ⟨fun i => (hAmpSum.1 i).ae_eq (hLin.symm.fun_comp fun a => a i),
      (hAmpSum.2.and hLin).mono fun _ ⟨hk, he⟩ => he.symm ▸ hk⟩
  have hD₁ := dilate_valid hL hAmpNew
  have hD₂ := dilate_valid hL hAmpSum
  have hEqD : dilate L (Bplus.test (Y + G)) =ᵐ[volume] dilate L (B.test Y + Bplus.test G) := by
    filter_upwards [(Measure.quasiMeasurePreserving_smul (volume : Measure Space3) hL.ne').ae hLin]
      with k hk
    funext i
    simp only [dilate, hk]
  rw [field_eq_of_ampLp_eq w hD₁ hD₂ (ampLp_congr hD₁ hD₂ hEqD)]
  refine areaExteriorRepresentative_expectation w B S hL hAmpY hAmpG (fun F _ hF => ?_) hA v
  have hFJ := smoothList_monoSupport hF hIJ
  have hDis (j : ModeIndex) : Disjoint (tsupport (G j)) (tsupport (F j)) := by
    obtain ⟨K, _, hK, hFK⟩ := hF.1
    obtain ⟨D, _, hD, hGD⟩ := hG.1
    exact Set.disjoint_left.mpr fun r hrG hrF =>
      ((hK (hFK j hrF)).2.trans_le ha).not_gt (hD (hGD j hrG)).1
  rw [realFrame_pair_congr (EventuallyEq.rfl) (hSame F hF).symm]
  change (pairAmp (Bplus.inverse (transformShape G)) (Bplus.inverse (transformShape F))).im = 0
  rw [Bplus.norm G F hGJ hFJ]
  have hσ := flatCone_smoothList_pairing hGJ hFJ
  rw [faceSigma_zero_disjoint hDis] at hσ
  rw [Complex.div_ofReal_im]
  have hZero : (shearGram (transformShape G) (transformShape F)).im = 0 := by linarith
  rw [hZero, zero_div]

end QG.Scalar.Laboratory
