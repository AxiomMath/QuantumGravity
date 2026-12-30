import QG.Scalar.Measurements.NullFaces.Flux.FaceSourceExtensionWeight
import QG.Scalar.Measurements.NullFaces.Flux.FaceSourceExtensionForm

/-! Complete the physical source family in the ordinary and energy-weighted amplitude norms. -/

noncomputable section

open Filter
open scoped Topology ENNReal InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory QG.Boson QG.Scalar.Fields

open private facePosition_tendsto from QG.Scalar.Measurements.NullFaces.Flux.FaceEnergySigma

set_option autoImplicit false

theorem stationWardLimit {c : Constants} {d M : ℝ}
    (hd : 0 < d) (hM : 0 ≤ M) {ι : Type} {r : ι → Profile} {y : ι → Amp}
    (hr : ∀ i, energyDomain true d (r i)) (hy : ∀ i, Amplitude (y i))
    (hw : ∀ i, Amplitude (toEnergy c (y i)))
    (hdense : ∀ G, energyDomain true d G → ∀ ε > (0:ℝ),
      ∃ i, energyForm true d (r i-G) < ENNReal.ofReal ε)
    (hσ : ∀ i j, 2*c.hbar*(pairAmp (y i) (y j)).im = c.hbar*faceSigma d (r i) (r j))
    (bound : ∀ i, normAmp (toEnergy c (y i)) ≤ M * ‖faceEnergy (hr i)‖)
    (lip : ∀ i j,
      dist (ampLp (y i)) (ampLp (y j)) ≤ (2*M) * dist (faceEnergy (hr i)) (faceEnergy (hr j)) ∧
      dist (ampLp (toEnergy c (y i))) (ampLp (toEnergy c (y j))) ≤
        M * dist (faceEnergy (hr i)) (faceEnergy (hr j)))
    (T : Amp → FaceAffineL2 d)
    (test : ∀ i f, Annular f → (pairAmp f (y i)).im = ⟪facePosition hd (hr i),T f⟫_ℝ) :
    ∃ u : Profile → Amp, (∀ G, ∀ hG : energyDomain true d G,
      Amplitude (u G) ∧ Amplitude (toEnergy c (u G)) ∧
      normAmp (toEnergy c (u G)) ≤ M * ‖faceEnergy hG‖ ∧
      ∀ f, Annular f → (pairAmp f (u G)).im = ⟪facePosition hd hG,T f⟫_ℝ) ∧
      ∀ G, energyDomain true d G → ∀ F, energyDomain true d F →
        2 * (pairAmp (u G) (u F)).im = faceSigma d G F := by
  classical
  let indices (G : Profile) (hG : energyDomain true d G) : ℕ → ι :=
    (faceEnergy_approx hd hr hdense hG).choose
  have hApprox (G : Profile) (hG : energyDomain true d G) :
      Tendsto (fun n => faceEnergy (hr (indices G hG n))) atTop (𝓝 (faceEnergy hG)) :=
    (faceEnergy_approx hd hr hdense hG).choose_spec
  have hLimit (G : Profile) (hG : energyDomain true d G) :
      ∃ a : Amp, (Amplitude a ∧ Amplitude (toEnergy c a) ∧
        normAmp (toEnergy c a) ≤ M * ‖faceEnergy hG‖ ∧
        ∀ f, Annular f → (pairAmp f a).im = ⟪facePosition hd hG,T f⟫_ℝ) ∧
        Tendsto (fun n => ampLp (y (indices G hG n))) atTop (𝓝 (ampLp a)) := by
    let i := indices G hG
    have hI := hApprox G hG
    obtain ⟨v, hv⟩ := faceLimit_of_dist (Y := fun n => ampLp (y (i n)))
      hI (show 0 < 2 * M + 1 by linarith only [hM]) (fun m n =>
        (lip (i m) (i n)).1.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
          dist_nonneg))
    obtain ⟨w, hwLimit⟩ := faceLimit_of_dist (Y := fun n => ampLp (toEnergy c (y (i n))))
      hI (show 0 < M + 1 by linarith only [hM]) (fun m n =>
        (lip (i m) (i n)).2.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
          dist_nonneg))
    have hScreen : v ∈ screenSpace :=
      screen_closed.mem_of_tendsto hv (Eventually.of_forall fun n => ampLp_mem_screenSpace (hy (i n)))
    let a := frameRep v
    have ha : Amplitude a := screen_valid ⟨v, hScreen⟩
    have haRep : ampLp a = v := screen_rep ⟨v, hScreen⟩
    have haLimit : Tendsto (fun n => ampLp (y (i n))) atTop (𝓝 (ampLp a)) := by
      rw [haRep]
      exact hv
    obtain ⟨haEnergy, haWeight⟩ := faceWeight_closed (fun k => Real.sqrt (c.hbar * ‖k‖))
      (fun n => hy (i n)) ha (fun n => hw (i n)) haLimit hwLimit
    change Amplitude (toEnergy c a) at haEnergy
    change ampLp (toEnergy c a) = w at haWeight
    refine ⟨a, ⟨ha, haEnergy, ?_, ?_⟩, haLimit⟩
    · rw [← ampLp_norm haEnergy, haWeight]
      refine le_of_tendsto_of_tendsto' hwLimit.norm (hI.norm.const_mul M) fun n => ?_
      rw [ampLp_norm (hw (i n))]
      exact bound (i n)
    · intro f hf
      have hPair := pair_tendsto (fun _ : ℕ => hf.1) (fun n => hy (i n))
        hf.1 ha tendsto_const_nhds haLimit
      have hPosition := facePosition_tendsto hd hG (fun n => hr (i n)) hI
      exact tendsto_nhds_unique_of_eventuallyEq
        (Complex.continuous_im.continuousAt.tendsto.comp hPair)
        (hPosition.inner (𝕜 := ℝ) tendsto_const_nhds)
        (Eventually.of_forall fun n => test (i n) f hf)
  let u (G : Profile) : Amp := if hG : energyDomain true d G then (hLimit G hG).choose else 0
  have hU (G : Profile) (hG : energyDomain true d G) :
      (Amplitude (u G) ∧ Amplitude (toEnergy c (u G)) ∧
        normAmp (toEnergy c (u G)) ≤ M * ‖faceEnergy hG‖ ∧
        ∀ f, Annular f → (pairAmp f (u G)).im = ⟪facePosition hd hG,T f⟫_ℝ) ∧
      Tendsto (fun n => ampLp (y (indices G hG n))) atTop (𝓝 (ampLp (u G))) := by
    rw [show u G = (hLimit G hG).choose from dite_eq_left hG]
    exact (hLimit G hG).choose_spec
  refine ⟨u, fun G hG => (hU G hG).1, ?_⟩
  intro G hG F hF
  have hPair := pair_tendsto (fun n => hy (indices G hG n)) (fun n => hy (indices F hF n))
    (hU G hG).1.1 (hU F hF).1.1 (hU G hG).2 (hU F hF).2
  have hSigma := faceSigma_tendsto hd hG hF (fun n => hr (indices G hG n))
    (fun n => hr (indices F hF n)) (hApprox G hG) (hApprox F hF)
  refine tendsto_nhds_unique_of_eventuallyEq
    ((Complex.continuous_im.continuousAt.tendsto.comp hPair).const_mul 2)
    hSigma (Eventually.of_forall fun n => ?_)
  apply mul_left_cancel₀ c.quantum.ne'
  rw [← mul_assoc, mul_comm c.hbar 2]
  exact hσ (indices G hG n) (indices F hF n)

end QG.Scalar.Measurements.Stations
