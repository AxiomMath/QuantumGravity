import QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureChiralNorm
import QG.Scalar.Measurements.Area.Modular.AreaMonopoleInteriorLogitFourier

/-! Identification of the scalar chiral test Gram with the logit Gram. -/

noncomputable section

open Filter Function MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Canonical.Null
open scoped ComplexConjugate ContDiff

namespace QG.Scalar.Laboratory

open private smoothList_line_data from QG.Scalar.Measurements.Area.Focusing.FlatConePairing
open private enclosurePhase from QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureCompactFourier
open private areaOrbit_band areaInteriorLogitProfile_domain
  from QG.Scalar.Measurements.Area.Modular.AreaSignedMonopoleModularOrbit

private abbrev chiralComplex : Hilbert := { E := ℂ }

private theorem chiralCompactFourier_eq_transform1 {a b : ℝ} {f : ℝ → ℝ}
    (hi : Integrable f) (hSupp : support f ⊆ Icc a b) (p : ℝ) :
    areaEnclosureCompactFourier a b (fun r => (f r : ℂ)) p = transform1 f p := by
  rw [areaEnclosureCompactFourier, transform1_of_integrable hi, ← integral_indicator measurableSet_Icc,
    div_eq_inv_mul, Complex.real_smul, Complex.ofReal_inv]
  congr 1
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    by_cases hx : x ∈ Icc a b
    · rw [indicator_of_mem hx, smul_eq_mul]
      congr 2
      unfold enclosurePhase
      push_cast
      ring
    · rw [indicator_of_notMem hx]
      simp [notMem_support.mp (fun h => hx (hSupp h))]

private theorem chiralScalarGram_integrand (c : Constants) {a b : ℝ} {f g : ℝ → ℝ}
    (hf : Integrable f) (hg : Integrable g) (hfs : support f ⊆ Icc a b)
    (hgs : support g ⊆ Icc a b) {p : ℝ} (hp : 0 < p) :
    conj (areaEnclosureChiral (H := chiralComplex) c a b (fun r => (f r : ℂ)) p) *
      areaEnclosureChiral (H := chiralComplex) c a b (fun r => (g r : ℂ)) p =
      (2 / (c.hbar : ℂ)) * ((p : ℂ) * conj (transform1 f p) * transform1 g p) := by
  unfold areaEnclosureChiral
  rw [chiralCompactFourier_eq_transform1 hf hfs, chiralCompactFourier_eq_transform1 hg hgs]
  simp only [Complex.real_smul, map_mul, Complex.conj_ofReal]
  have he : (↑(Real.sqrt (2*p/c.hbar)) : ℂ)^2 = 2 * (p : ℂ) / (c.hbar : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity [c.quantum])]
    push_cast
    rfl
  calc
    _ = (↑(Real.sqrt (2*p/c.hbar)) : ℂ)^2 * (conj (transform1 f p) * transform1 g p) := by ring
    _ = _ := by rw [he]; ring

/-- In each angular coordinate the chiral positive-frequency Gram of
the compact logit tests is exactly the original physical logit weight.
Both frequency integrations use Lebesgue measure. -/
theorem areaEnclosureChiralScalar_logitGram {c : Constants} {x : Realized c}
    {e : QG.Canonical.Background x} {H : Harmonics} {I : Band}
    (B : FlatInverse e H I) {f g : ℝ → ℝ} {R S : ℝ}
    (hf : ContDiff ℝ ∞ f) (hfR : ∀ u, R < |u| → f u = 0)
    (hg : ContDiff ℝ ∞ g) (hgS : ∀ u, S < |u| → g u = 0) :
    let F := areaInteriorLogitProfile I.A I.B f
    let G := areaInteriorLogitProfile I.A I.B g
    let K (q : ℝ → ℝ) := areaEnclosureChiral (H := chiralComplex) c I.A I.B (fun r => (q r : ℂ))
    (∫ p in Ioi (0 : ℝ), conj (K F p) * K G p) =
      ∫ p, (areaMonopoleLogitWeight c p : ℂ) * (conj (transform1 f p) * transform1 g p) := by
  dsimp only
  let F := areaInteriorLogitProfile I.A I.B f
  let G := areaInteriorLogitProfile I.A I.B g
  obtain ⟨hFK, hFI, hFS, hF⟩ := areaInteriorLogitProfile_domain (areaOrbit_band I) hf hfR
  obtain ⟨hGK, hGI, hGS, hG⟩ := areaInteriorLogitProfile_domain (areaOrbit_band I) hg hgS
  change ContDiff ℝ ∞ F at hF
  change ContDiff ℝ ∞ G at hG
  have hFK' : HasCompactSupport F := hFK.of_isClosed_subset isClosed_closure hFS
  have hGK' : HasCompactSupport G := hGK.of_isClosed_subset isClosed_closure hGS
  have hfs : support F ⊆ Icc I.A I.B := subset_closure.trans (hFS.trans (hFI.trans Ioo_subset_Icc_self))
  have hgs : support G ⊆ Icc I.A I.B := subset_closure.trans (hGS.trans (hGI.trans Ioo_subset_Icc_self))
  have hFint := hF.continuous.integrable_of_hasCompactSupport (μ := volume) hFK'
  have hGint := hG.continuous.integrable_of_hasCompactSupport (μ := volume) hGK'
  have hBf := areaInteriorMonopoleOrbit_eq_signed B hf hfR 0
  have hBg := areaInteriorMonopoleOrbit_eq_signed B hg hgS 0
  have hShift (a : ℝ → ℝ) : areaMonopoleLogitShift a 0 = a := by
    funext r
    simp [areaMonopoleLogitShift]
  rw [hShift f] at hBf
  rw [hShift g] at hBg
  have hFY := (areaInteriorMonopoleOrbit_domain B hf hfR 0).1
  have hGY := (areaInteriorMonopoleOrbit_domain B hg hgS 0).1
  rw [hShift f] at hFY
  rw [hShift g] at hGY
  have hFline := (smoothList_line_data hFY scalarMonopoleMode).1
  have hGline := (smoothList_line_data hGY scalarMonopoleMode).1
  simp only [scalarMonopole, ite_true] at hFline hGline
  have hPair : pairAmp (areaInteriorMonopoleOrbit B f 0) (areaInteriorMonopoleOrbit B g 0) =
      pairAmp (scalarMonopoleSignedAmp c H I F) (scalarMonopoleSignedAmp c H I G) := by
    unfold pairAmp
    apply integral_congr_ae
    filter_upwards [hBf,hBg] with p hp hq
    rw [hp,hq]
  have hComp := (areaMonopoleInteriorLogitGram_fourier B hf hfR hg hgS 0).2
  obtain ⟨hF1, hF2, hF3, hF4, hF5, hF6⟩ := hFline
  obtain ⟨hG1, hG2, hG3, hG4, hG5, hG6⟩ := hGline
  rw [hPair, scalarMonopoleSignedAmp_gram c H I
    ⟨hF1, hF2, hF3, hF4, hF5, hF6⟩ ⟨hG1, hG2, hG3, hG4, hG5, hG6⟩] at hComp
  rw [← hComp]
  simp only [modeFourierPair, scalarMonopole, ite_true]
  calc
    _ = ∫ p in Ioi (0 : ℝ), (2 / (c.hbar : ℂ)) * ((p : ℂ) * conj (transform1 F p) * transform1 G p) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro p hp
      exact chiralScalarGram_integrand c hFint hGint hfs hgs hp
    _ = _ := by rw [integral_const_mul]; ring

end QG.Scalar.Laboratory
