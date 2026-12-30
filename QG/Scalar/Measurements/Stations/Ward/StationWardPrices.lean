import QG.Scalar.Measurements.Stations.Ward.StationWardLimit
import QG.Scalar.Measurements.Stations.Ward.StationWardSplit

/-! Weak readings yield both amplitude estimates required by the Ward extension. -/

noncomputable section

open MeasureTheory
open scoped ENNReal InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory QG.Boson QG.Scalar.Fields QG.Scalar.Geometry

open private pair_toEnergy_left from QG.Scalar.Laboratory.Newton.Probes.NewtonHitModes

set_option autoImplicit false

private theorem wardEnergy_of_weak (c : Constants) {z : Amp} (hz : Amplitude (toEnergy c z))
    {K : ℝ} (hK : 0 ≤ K)
    (test : ∀ f, Annular f → |(pairAmp (toEnergy c f) z).im| ≤ K * normAmp f) :
    normAmp (toEnergy c z) ≤ K := by
  apply normAmp_le_of_annular_im_bound hz hK
  intro f hf
  rw [← pair_conj f (toEnergy c z), Complex.conj_im, abs_neg, ← pair_toEnergy_left]
  exact test f hf

theorem stationWardPrices {c : Constants} {d M : ℝ}
    (hd : 0 < d) (hM : 0 ≤ M) {ι : Type} {r : ι → Profile} {y : ι → Amp}
    (hr : ∀ i, energyDomain true d (r i)) (hy : ∀ i, Amplitude (y i))
    (hw : ∀ i, Amplitude (toEnergy c (y i)))
    (hdense : ∀ G, energyDomain true d G → ∀ ε > (0:ℝ),
      ∃ i, energyForm true d (r i-G) < ENNReal.ofReal ε)
    (hσ : ∀ i j, 2*c.hbar*(pairAmp (y i) (y j)).im = c.hbar*faceSigma d (r i) (r j))
    (T : Amp → FaceAffineL2 d)
    (test : ∀ i f, Annular f → (pairAmp f (y i)).im = ⟪facePosition hd (hr i),T f⟫_ℝ)
    (price : ∀ G, ∀ hG : energyDomain true d G, ∀ f, Annular f →
      |⟪facePosition hd hG,T f⟫_ℝ| ≤ M * ‖faceEnergy hG‖ * normAmp (toEnergy c f) ∧
      |⟪facePosition hd hG,T (toEnergy c f)⟫_ℝ| ≤ M * ‖faceEnergy hG‖ * normAmp f) :
    ∃ u : Profile → Amp, (∀ G, ∀ hG : energyDomain true d G,
      Amplitude (u G) ∧ Amplitude (toEnergy c (u G)) ∧
      normAmp (toEnergy c (u G)) ≤ M * ‖faceEnergy hG‖ ∧
      ∀ f, Annular f → (pairAmp f (u G)).im = ⟪facePosition hd hG,T f⟫_ℝ) ∧
      ∀ G, energyDomain true d G → ∀ F, energyDomain true d F →
        2 * (pairAmp (u G) (u F)).im = faceSigma d G F := by
  have hBound (i : ι) : normAmp (toEnergy c (y i)) ≤ M * ‖faceEnergy (hr i)‖ := by
    apply wardEnergy_of_weak c (hw i) (mul_nonneg hM (norm_nonneg _))
    intro f hf
    rw [test i (toEnergy c f) (stationAnnularEnergy c hf)]
    exact (price (r i) (hr i) f hf).2
  let hDiff (i j : ι) : energyDomain true d (r i-r j) := faceEnergy_sub hd (hr i) (hr j)
  have hNorm (i j : ι) : ‖faceEnergy (hDiff i j)‖ = dist (faceEnergy (hr i)) (faceEnergy (hr j)) := by
    change ‖faceEnergy (faceEnergy_sub hd (hr i) (hr j))‖ = _
    rw [faceEnergy_sub_eq hd, dist_eq_norm]
  have hRead (i j : ι) (f : Amp) (hf : Annular f) :
      (pairAmp f (y i-y j)).im = ⟪facePosition hd (hDiff i j),T f⟫_ℝ := by
    have hPosition : facePosition hd (hDiff i j) =
        facePosition hd (hr i) - facePosition hd (hr j) :=
      MemLp.toLp_sub (facePosition_memLp hd (hr i)) (facePosition_memLp hd (hr j))
    rw [← ampLp_inner hf.1 (amplitude_sub (hy i) (hy j)), ampLp_sub (hy i) (hy j),
      inner_sub_right, ampLp_inner hf.1 (hy i), ampLp_inner hf.1 (hy j), Complex.sub_im,
      test i f hf, test j f hf, hPosition, inner_sub_left]
  have hLip (i j : ι) :
      dist (ampLp (y i)) (ampLp (y j)) ≤ (2*M) * dist (faceEnergy (hr i)) (faceEnergy (hr j)) ∧
      dist (ampLp (toEnergy c (y i))) (ampLp (toEnergy c (y j))) ≤
        M * dist (faceEnergy (hr i)) (faceEnergy (hr j)) := by
    let K := M * dist (faceEnergy (hr i)) (faceEnergy (hr j))
    have hK : 0 ≤ K := mul_nonneg hM dist_nonneg
    have hWeak (f : Amp) (hf : Annular f) :
        |(pairAmp f (y i-y j)).im| ≤ K * normAmp (toEnergy c f) ∧
        |(pairAmp (toEnergy c f) (y i-y j)).im| ≤ K * normAmp f := by
      rw [hRead i j f hf, hRead i j (toEnergy c f) (stationAnnularEnergy c hf)]
      simpa only [hNorm, K] using price (r i-r j) (hDiff i j) f hf
    have hWeighted : toEnergy c (y i-y j) = toEnergy c (y i) - toEnergy c (y j) := by
      funext k
      simp only [toEnergy, weightedAmp, Pi.sub_apply, smul_sub]
    constructor
    · rw [dist_eq_norm, ← ampLp_sub (hy i) (hy j), ampLp_norm (amplitude_sub (hy i) (hy j))]
      calc
        _ ≤ K + K := stationWardSplit c (amplitude_sub (hy i) (hy j)) hK hK
          (fun f hf => (hWeak f hf).1) (fun f hf => (hWeak f hf).2)
        _ = _ := by dsimp [K]; ring
    · have hValid : Amplitude (toEnergy c (y i-y j)) := by
        rw [hWeighted]
        exact amplitude_sub (hw i) (hw j)
      rw [dist_eq_norm, ← ampLp_sub (hw i) (hw j), ← hWeighted, ampLp_norm hValid]
      exact wardEnergy_of_weak c hValid hK (fun f hf => (hWeak f hf).2)
  exact stationWardLimit hd hM hr hy hw hdense hσ hBound hLip T test

end QG.Scalar.Measurements.Stations
