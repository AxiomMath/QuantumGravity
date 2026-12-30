import QG.Scalar.Measurements.Stations.Rays.StationCauchyWeights
import QG.Scalar.Measurements.Stations.Rays.StationCutAnnular
import QG.Scalar.Geometry.Radial.Mesh.RadialFittedAmplitude

/-! The ordinary restriction and compact pairing recover both energy weights. -/

noncomputable section

open QG.ScalarModel QG.ScalarModel.Null QG.Boson

namespace QG.Scalar.Measurements.Stations

open QG.Scalar.Geometry

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1500000

theorem stationCauchyOfRestriction (c : Constants) {a : Bool}
    {S : Finset ModeIndex} {P : Finset StationPolarIndex} {b t M : ℝ}
    (ht : 0 < t) (hM : 1 ≤ M) {read : Amp → StationCutList b S P → Prop}
    (q p : Amp → StationCutSlot S P → ℝ → ℝ)
    (hq : ∀ f, Annular f → (∀ i, StationCutRegular t (q f i) (p f i)) ∧
      ‖stationCauchyCut t a (q f) (p f)‖ ≤ M * normAmp (toEnergy c f) ∧
      read f (stationCauchyCut b a (q f) (p f)))
    (u : StationCutList t S P → Amp)
    (hu : ∀ z, StationCauchyTest a z → Amplitude (u z) ∧ Amplitude (toEnergy c (u z)) ∧
      Amplitude (toAmp c (u z)) ∧ normAmp (toEnergy c (u z)) ≤ M * ‖z‖ ∧
      ∀ f, Annular f → (stationCauchyCut t a (q f) (p f)).form z = -2 * (pairAmp f (u z)).im)
    (ccr : ∀ z, StationCauchyTest a z → ∀ v, StationCauchyTest a v →
      -2 * (pairAmp (u z) (u v)).im = z.form v) :
    StationCauchy c a t M read ∧ StationCauchyWeights c a t (M * max (1+t) (Real.sqrt 5)) read := by
  constructor
  · refine ⟨fun f => stationCauchyCut t a (q f) (p f), ?_, u, ?_, ccr⟩
    · intro f hf
      obtain ⟨hReg, hBound, hRead⟩ := hq f hf
      exact ⟨hBound, q f, p f, hReg, rfl, hRead⟩
    · intro z hz
      obtain ⟨hU, hEnergy, _, hBound, hRead⟩ := hu z hz
      exact ⟨hU, hEnergy, hBound, hRead⟩
  · let C := max (1+t) (Real.sqrt 5)
    have hC : 0 ≤ C := (add_nonneg zero_le_one ht.le).trans (le_max_left ..)
    have hM₀ : 0 ≤ M := zero_le_one.trans hM
    have hTest (g r : StationCutSlot S P → ℝ → ℝ) (hs : StationCauchySmooth t g r) :
        StationCauchyTest a (stationCauchyCut t a g r) := by
      intro i
      obtain ⟨hg, hr, hgc, hrc, hgs, hrs⟩ := hs i
      exact ⟨g i, r i, hg, hr, hgc, hrc, hgs, hrs, rfl⟩
    refine ⟨q, p, fun f hf => ⟨(hq f hf).1, (hq f hf).2.2⟩,
      fun g r => u (stationCauchyCut t a g r), ?_, ?_⟩
    · intro g r hs
      let z := stationCauchyCut t a g r
      obtain ⟨hU, hEnergy, hAmp, hBound, hRead⟩ := hu z (hTest g r hs)
      have hPair (f : Amp) (hf : Annular f) :
          stationCauchyForm t (q f) (p f) g r = -2 * (pairAmp f (u z)).im :=
        (stationCauchyForm_eq ht a (hq f hf).1 hs.regular).symm.trans (hRead f hf)
      refine ⟨hU, hEnergy, hAmp, ?_, ?_, hPair⟩
      · have hSize := (stationCauchySize_bound ht a g r hs.regular).1
        rw [mul_assoc]
        exact hBound.trans (mul_le_mul_of_nonneg_left
          (hSize.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (Real.sqrt_nonneg _))) hM₀)
      · intro L hL hDual
        apply normAmp_le_of_annular_im_bound hAmp (mul_nonneg (mul_nonneg hM₀ hC) hL)
        intro f hf
        let y := toAmp c f
        have hy : Annular y := stationAnnularAmp c hf
        have hRestriction : ‖stationCauchyCut t a (q y) (p y)‖ ≤ M * normAmp f := by
          simpa only [y, stationCutUndo c hf] using (hq y hy).2.1
        have hSize := (stationCauchySize_bound ht a (q y) (p y) (hq y hy).1).2
        have hDualBound := hDual (q y) (p y) (hq y hy).1
        have hNorm : 0 ≤ normAmp f := Real.sqrt_nonneg _
        calc
          |(pairAmp (toAmp c (u z)) f).im| = |(pairAmp y (u z)).im| := by
            rw [← pair_conj f, Complex.conj_im, abs_neg, stationCutPairSwap]
          _ ≤ 2 * |(pairAmp y (u z)).im| := by linarith only [abs_nonneg (pairAmp y (u z)).im]
          _ = |stationCauchyForm t (q y) (p y) g r| := by
            rw [hPair y hy, abs_mul]
            norm_num
          _ ≤ L * stationCauchySize t a (q y) (p y) := hDualBound
          _ ≤ L * (C * (M * normAmp f)) := by
            apply mul_le_mul_of_nonneg_left _ hL
            exact hSize.trans ((mul_le_mul_of_nonneg_right (le_max_left ..) (norm_nonneg _)).trans
              (mul_le_mul_of_nonneg_left hRestriction hC))
          _ = (M * C * L) * normAmp f := by ring
    · intro g r hs h s hh
      exact (ccr _ (hTest g r hs) _ (hTest h s hh)).trans
        (stationCauchyForm_eq ht a hs.regular hh.regular)

end QG.Scalar.Measurements.Stations
