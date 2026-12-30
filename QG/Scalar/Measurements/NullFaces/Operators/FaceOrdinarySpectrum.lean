import QG.Scalar.Measurements.NullFaces.Operators.FaceOccupationCut
import QG.Scalar.Measurements.NullFaces.Operators.FaceCircular
import QG.Scalar.Measurements.NullFaces.Operators.FacePassiveGroup

/-! The signed occupations in circular coordinates give the ordinary passive
spectral resolution with the original combined hard-cut support. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical InnerProductSpace

namespace QG.Scalar.Laboratory
open QG.ScalarModel QG.Boson QG.Recognition QG.Witness

open private facePassiveTriple faceAllVectors_total from QG.Scalar.Measurements.NullFaces.Operators.FacePassivePath

variable {H Y : Hilbert} {hbar : ℝ} {ι : Type} {u : ι → Amp} {s : Finset ι}
  {e : Space3 → ℝ} {w : s → ℝ}

variable (F : Fock H hbar) (hu : ∀ i, Amplitude (u i))
  (hOrtho : ∀ i j, pairAmp (u i) (u j) = if i = j then 1 else 0)
  (J : Split H (faceSelectedFock F u s) Y)

set_option maxHeartbeats 1200000 in
theorem facePassiveOrdinarySpectrum_exists (he : Measurable e) (he₀ : ∀ k, 0 ≤ e k)
    (hSupport : ∀ i : s, ∀ᵐ k ∂volume, e k ≠ w i → u i k = 0)
    (B : Spectrum (faceSelectedFock F u s)) (C : Spectrum Y)
    (hB : ∀ t c, B.bounded (wave t) (faceSelectedExp F u s c) =
      faceSelectedExp F u s (faceStepCoordinates w t c))
    (hB₀ : ∀ v, ∀ᵐ b ∂B.law v, 0 ≤ b)
    (hC : ∀ v a, C.law (J.pair v a) = faceCombinedLaw (faceStepEnergy F he) B v a)
    (hWave : ∀ t v a, C.bounded (wave t) (J.pair v a) =
      J.pair ((faceStepEnergy F he).bounded (wave t) v) (B.bounded (wave t) a))
    {ε d : ℝ} (hε : 0 < ε) (hw : ∀ i, ε ≤ w i) :
    ∃ S : Spectrum Y,
      (∀ t v, facePassivePath F hu hOrtho J t v = S.bounded (wave t) v) ∧
      ∀ v, C.P (Iic d) v = v →
        ∀ᵐ a ∂S.law v, a ∈ Icc (-(2 * (d / ε))) (2 * (d / ε)) := by
  let T := faceSelectedSplit (s := s) F hu hOrtho
  let A := faceStepEnergy F he
  obtain ⟨R, hR, hA⟩ := faceStepEnergy_splitLaw F hu hOrtho he hSupport B hB
  have hR₀ (r : (faceRemainderFock F u s).E) : ∀ᵐ a ∂(R.law r), 0 ≤ a := by
    rw [hR]
    exact faceStepLaw_nonneg F he he₀ _
  obtain ⟨Nplus, hNplus, hCutplus⟩ := faceSelectedOccupationCut F hu he hSupport B hB hε hw 1 (by norm_num)
  obtain ⟨Nminus, hNminus, hCutminus⟩ := faceSelectedOccupationCut F hu he hSupport B hB hε hw (-1) (by norm_num)
  have hZeroMeas : Measurable (fun _ : Space3 => (0 : ℝ)) := measurable_const
  obtain ⟨R₀, hR₀Law, _⟩ := faceRemainderStepRestricted_exists F hu hOrtho hZeroMeas
    (w := fun _ => 0) (fun i => ae_of_all _ fun _ h => (h rfl).elim)
  have hr (r : (faceRemainderFock F u s).E) : ∀ᵐ a ∂(R₀.law r), a ∈ ({0} : Set ℝ) := by
    rw [hR₀Law]
    exact faceStepLaw_constant_zero F _
  have hR₀Proj : R₀.P ({0} : Set ℝ) = 1 :=
    ContinuousLinearMap.ext fun r => projectionFixed R₀ (measurableSet_singleton 0) (hr r)
  have hR₀Wave (t : ℝ) (r : (faceRemainderFock F u s).E) : R₀.bounded (wave t) r = r := by
    have hId : R₀.bounded (wave t) = (1 : Op (faceRemainderFock F u s)) := by
      apply operatorDiag
      intro q
      rw [one_apply_eq_self, boundedDiag R₀ (waveBB t)]
      calc
        _ = ∫ a, (1 : ℝ → ℂ) a ∂(R₀.law q) := by
          apply integral_congr_ae
          filter_upwards [hr q] with a ha
          rw [mem_singleton_iff] at ha
          simp [ha, wave]
        _ = _ := by rw [← boundedDiag R₀ bbOne, boundedOne]
    exact DFunLike.congr_fun hId r
  obtain ⟨N₁, hN₁Law, hN₁Wave⟩ := faceCombinedEnergy_exists T Nplus R₀
  obtain ⟨N, hNLaw, hNWave⟩ := faceCombinedEnergy_exists J N₁ Nminus
  let V := faceCircular F hu hOrtho J
  let U := facePassivePath F hu hOrtho J
  have hInter (t : ℝ) (v : Y.E) : V (U t v) = N.bounded (wave t) (V v) := by
    apply faceCircular_passive F hu hOrtho J N _ t v
    intro q a b r
    unfold facePassiveTriple
    rw [hNWave, hN₁Wave, hNplus, hNminus, hR₀Wave]
  have hGroup (t q : ℝ) (v : Y.E) : U t (U q v) = U (t + q) v :=
    DFunLike.congr_fun (facePassivePath_add F hu hOrtho J t q) v
  have hChar (v : Y.E) (t : ℝ) :
      ⟪v, U t v⟫_ℂ = ∫ a, wave t a ∂N.law (V v) := by
    rw [← V.inner_map_map, hInter, boundedDiag N (waveBB t)]
  obtain ⟨S, hS, hSWave⟩ := spectralOfCharacters wave waveBB waveZero waveAdd waveNeg
    waveDetermines U hGroup (faceAllVectors_total Y) (fun v => N.finite (V v)) hChar
  refine ⟨S, hSWave, fun v hv => ?_⟩
  rw [hS v]
  let z := V v
  have hz : C.P (Iic d) z = z := by
    dsimp only [z, V]
    rw [faceCircular_energy F hu hOrtho J he hSupport B C hB hWave _ measurableSet_Iic, hv]
  have hL := faceCombined_cut_left J A B C hC hB₀ d z hz
  have hRight := faceCombined_cut_right J A B C hC (faceStepLaw_nonneg F he he₀) d z hz
  have hSelected (x : H.E) (hx : A.P (Iic d) x = x) :
      T.left.pull (B.P (Iic d)) x = x :=
    faceCombined_cut_left T B R A hA hR₀ d x hx
  let E := Icc (-(d / ε)) (d / ε)
  have hE : MeasurableSet E := measurableSet_Icc
  have hSystem (x : H.E) (hx : A.P (Iic d) x = x) : N₁.P E x = x := by
    have hplus : T.left.pull (Nplus.P E) x = x :=
      faceSplit_left_fixed T (B.P (Iic d)) (Nplus.P E)
        (fun y => hCutplus _ (faceProjection_idem B measurableSet_Iic y)) x (hSelected x hx)
    have hZ : T.right.pull (R₀.P ({0} : Set ℝ)) x = x := by
      rw [hR₀Proj, faceSplit_right_unit, one_apply_eq_self]
    apply faceCombined_cut_of_factors T Nplus R₀ N₁ hN₁Law hE (measurableSet_singleton 0) hE _ x hplus hZ
    intro a ha b hb
    rw [mem_singleton_iff] at hb
    simpa only [hb, add_zero] using ha
  have hL' := faceSplit_left_fixed J (A.P (Iic d)) (N₁.P E)
    (fun x => hSystem _ (faceProjection_idem A measurableSet_Iic x)) z hL
  have hRight' := faceSplit_right_fixed J (B.P (Iic d)) (Nminus.P E)
    (fun x => hCutminus _ (faceProjection_idem B measurableSet_Iic x)) z hRight
  apply (faceProjection_fixed_ae N measurableSet_Icc z).mp
  apply faceCombined_cut_of_factors J N₁ Nminus N hNLaw hE hE measurableSet_Icc _ z hL' hRight'
  intro a ha b hb
  exact ⟨by linarith [ha.1, hb.1], by linarith [ha.2, hb.2]⟩

end QG.Scalar.Laboratory
