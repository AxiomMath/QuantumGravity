import QG.Scalar.Measurements.NullFaces.Operators.FaceOrdinaryGenerator

/-! Ordinary-generator data for the same combined dyadic resolution and entry cuts. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical InnerProductSpace Topology

namespace QG.Scalar.Laboratory
open QG.ScalarModel QG.Boson QG.Recognition QG.Witness

open private faceCoherent_total faceSwap_pairTotal from QG.Scalar.Measurements.NullFaces.Operators.FaceSelectedFock
open private faceStepEnergy_splitPhase faceStepCoordinates_passiveLeft faceStepCoordinates_passiveRight
  from QG.Scalar.Measurements.NullFaces.Operators.FacePassiveCut
open private faceStepEnergy_vacuumLaw from QG.Scalar.Measurements.NullFaces.Operators.FacePassiveDyadic

variable {H Y : Hilbert} {hbar R : ℝ} {ι : Type} {u : ι → Amp} {s : Finset ι}
  {e : Space3 → ℝ} {w : s → ℝ}

variable (F : Fock H hbar) (hu : ∀ i, Amplitude (u i))
  (hOrtho : ∀ i j, pairAmp (u i) (u j) = if i = j then 1 else 0)
  (J : Split H (faceSelectedFock F u s) Y)

theorem facePassiveCombined_commute (he : Measurable e)
    (hSupport : ∀ i : s, ∀ᵐ k ∂volume, e k ≠ w i → u i k = 0)
    (B : Spectrum (faceSelectedFock F u s)) (C : Spectrum Y)
    (hB : ∀ t c, B.bounded (wave t) (faceSelectedExp F u s c) =
      faceSelectedExp F u s (faceStepCoordinates w t c))
    (hC : ∀ v a, C.law (J.pair v a) = faceCombinedLaw (faceStepEnergy F he) B v a)
    (θ : ℝ) (E : Set ℝ) (hE : MeasurableSet E) (v : Y.E) :
    C.P E (facePassivePath F hu hOrtho J θ v) = facePassivePath F hu hOrtho J θ (C.P E v) := by
  apply faceEnergy_commute_of_character C (facePassivePath F hu hOrtho J θ) _ hE v
  intro t
  let U := facePassivePath F hu hOrtho J θ
  let D := faceSelectedSplit (s := s) F hu hOrtho
  let A := C.bounded (wave t)
  have hR : Total (faceRemainderExp F u s) := faceCoherent_total _
  have hTotal := faceSwap_pairTotal J (faceSwap_pairTotal D (faceSelectedExp_total F u s) hR)
    (faceSelectedExp_total F u s)
  have hComm : A.comp U.toLinearIsometry.toContinuousLinearMap =
      U.toLinearIsometry.toContinuousLinearMap.comp A := by
    apply onTotal hTotal
    rintro ⟨⟨a,g⟩,b⟩
    change C.bounded (wave t) (facePassivePath F hu hOrtho J θ
      (J.pair (D.pair (faceSelectedExp F u s a) (faceRemainderExp F u s g))
        (faceSelectedExp F u s b))) =
      facePassivePath F hu hOrtho J θ (C.bounded (wave t)
        (J.pair (D.pair (faceSelectedExp F u s a) (faceRemainderExp F u s g))
          (faceSelectedExp F u s b)))
    simp only [D, facePassivePath_pair, faceCombined_wave_of_law J _ B C hC, hB,
      faceStepEnergy_splitPhase F hu hOrtho he hSupport,
      faceStepCoordinates_passiveLeft, faceStepCoordinates_passiveRight]
  exact DFunLike.congr_fun hComm

/-- Use a supplied combined resolution directly from its product laws. -/
theorem facePassiveOrdinaryGenerator_of_combined (he : Measurable e) (he₀ : ∀ k, 0 ≤ e k)
    (hSupport : ∀ i : s, ∀ᵐ k ∂volume, e k ≠ w i → u i k = 0)
    (B : Spectrum (faceSelectedFock F u s)) (C : Spectrum Y)
    (hB : ∀ t c, B.bounded (wave t) (faceSelectedExp F u s c) =
      faceSelectedExp F u s (faceStepCoordinates w t c))
    (hB₀ : ∀ v, ∀ᵐ b ∂B.law v, 0 ≤ b)
    (hC : ∀ v a, C.law (J.pair v a) = faceCombinedLaw (faceStepEnergy F he) B v a)
    {ε d : ℝ} (hε : 0 < ε) (hw : ∀ i, ε ≤ w i) (hd : 0 ≤ d) :
    ∃ O : Op Y, IsSelfAdjoint O ∧ ‖O‖ ≤ 2 * (d / ε) ∧
      ∀ v, C.P (Iic d) v = v → ∀ t,
        HasDerivAt (fun q => facePassivePath F hu hOrtho J q v)
          (Complex.I • O (facePassivePath F hu hOrtho J t v)) t :=
  facePassiveOrdinaryGenerator_exists F hu hOrtho J he he₀ hSupport B C hB hB₀ hC
    (faceCombined_wave_of_law J _ B C hC) hε hw hd
    (fun t v => facePassiveCombined_commute F hu hOrtho J he hSupport B C hB hC t _ measurableSet_Iic v)

private theorem faceDyadic_positive_floor (m : s → ℤ) (hR : 0 < R) :
    ∃ ε > 0, ∀ i, ε ≤ R * (2 : ℝ) ^ (m i) := by
  have h (f : Finset s) : ∃ ε > 0, ∀ i ∈ f, ε ≤ R * (2 : ℝ) ^ (m i) := by
    induction f using Finset.induction_on with
    | empty => exact ⟨1, zero_lt_one, by simp⟩
    | insert i f hi ih =>
      obtain ⟨ε, hε, hw⟩ := ih
      refine ⟨min ε (R * (2 : ℝ) ^ (m i)), lt_min hε (mul_pos hR (zpow_pos (by norm_num) _)), ?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (hw _ hj)
  obtain ⟨ε, hε, hw⟩ := h Finset.univ
  exact ⟨ε, hε, fun i => hw i (Finset.mem_univ _)⟩

set_option maxHeartbeats 1200000 in
/-- On the actual system-plus-auxiliary dyadic resolution, every nonnegative
combined cut admits a bounded ordinary generator. The finite-family positive
band floor is independent of the cut, angle, and input vector. -/
theorem facePassiveDyadicOrdinary_exists (hh : 0 ≤ hbar) (hR : 0 < R)
    (m : s → ℤ)
    (hBand : ∀ i : s, ∀ᵐ k ∂volume,
      hbar * ‖k‖ ∉ Ioc (R * (2 : ℝ) ^ (m i - 1)) (R * (2 : ℝ) ^ (m i)) → u i k = 0) :
    ∃ ε > 0, (∀ i, ε ≤ R * (2 : ℝ) ^ (m i)) ∧
    ∃ (B : Spectrum (faceSelectedFock F u s)) (C : Spectrum Y),
      (∀ a, B.law a = (faceStepEnergy F (faceDyadicSymbol_measurable hbar R)).law (a : H.E)) ∧
      (∀ v a, C.law (J.pair v a) = faceCombinedLaw
        (faceStepEnergy F (faceDyadicSymbol_measurable hbar R)) B v a) ∧
      (B.law (faceSelectedVacuum F u s) = Measure.dirac 0) ∧
      (∀ v, C.law (faceAuxiliaryInput F J v) =
        (faceStepEnergy F (faceDyadicSymbol_measurable hbar R)).law v) ∧
      (∀ θ (E : Set ℝ), MeasurableSet E → ∀ v : Y.E,
        C.P E (facePassivePath F hu hOrtho J θ v) = facePassivePath F hu hOrtho J θ (C.P E v)) ∧
      (∀ θ D (v : H.E),
        let z := faceAuxiliaryInput F J (F.energy.P (Iic D) v)
        C.P (Iic (2 * D)) (facePassivePath F hu hOrtho J θ z) =
          facePassivePath F hu hOrtho J θ z) ∧
      ∀ d ≥ 0, ∃ O : Op Y, IsSelfAdjoint O ∧ ‖O‖ ≤ 2 * (d / ε) ∧
        ∀ v, C.P (Iic d) v = v → ∀ t, HasDerivAt (fun q => facePassivePath F hu hOrtho J q v)
          (Complex.I • O (facePassivePath F hu hOrtho J t v)) t := by
  let he := faceDyadicSymbol_measurable hbar R
  let A := faceStepEnergy F he
  have hSupport (i : s) : ∀ᵐ k ∂volume, faceDyadicSymbol hbar R k ≠ R * (2 : ℝ) ^ (m i) → u i k = 0 := by
    filter_upwards [hBand i] with k hk h
    exact hk fun hMem => h (faceDyadicRound_band hR (m i) hMem)
  have ha₀ (k : Space3) : 0 ≤ faceDyadicSymbol hbar R k :=
    (mul_nonneg hh (norm_nonneg k)).trans (faceDyadicRound_bounds hR (mul_nonneg hh (norm_nonneg k))).1
  obtain ⟨B, hBLaw, hBWave⟩ := faceSelectedStepRestricted_exists F hu he hSupport
  have hB₀ (v : (faceSelectedFock F u s).E) : ∀ᵐ b ∂B.law v, 0 ≤ b := by
    rw [hBLaw]
    exact faceStepLaw_nonneg F he ha₀ _
  obtain ⟨C, hC, _⟩ := faceCombinedEnergy_exists J A B
  have hComm := facePassiveCombined_commute F hu hOrtho J he hSupport B C hBWave hC
  obtain ⟨ε, hε, hw⟩ := faceDyadic_positive_floor m hR
  have hVac : B.law (faceSelectedVacuum F u s) = Measure.dirac 0 := by
    rw [hBLaw]
    change A.law (F.expVec (faceModeWave u s 0)) = _
    rw [faceModeWave_zero]
    exact faceStepEnergy_vacuumLaw F he
  have hEntryLaw (v : H.E) : C.law (faceAuxiliaryInput F J v) = A.law v := by
    change C.law (J.pair v (faceSelectedVacuum F u s)) = A.law v
    let := A.finite v
    have hAdd : Measurable (fun p : ℝ × ℝ => p.1 + p.2) := by fun_prop
    rw [hC, faceCombinedLaw, hVac, Measure.prod_dirac, Measure.map_map hAdd measurable_prodMk_right]
    rw [show (fun p : ℝ × ℝ => p.1 + p.2) ∘ (fun x : ℝ => (x, 0)) = id by
      funext y
      exact add_zero y, Measure.map_id]
  refine ⟨ε, hε, hw, B, C, hBLaw, hC, hVac, hEntryLaw, hComm, ?_, ?_⟩
  · intro θ D v
    let x := F.energy.P (Iic D) v
    let z := faceAuxiliaryInput F J x
    change C.P (Iic (2 * D)) (facePassivePath F hu hOrtho J θ z) = _
    rw [hComm θ _ measurableSet_Iic z]
    congr 1
    apply projectionFixed C measurableSet_Iic
    rw [hEntryLaw]
    exact (faceProjection_fixed_ae A measurableSet_Iic x).mp (faceDyadicEnergy_entryCut F hh hR D v)
  · intro d hd
    exact facePassiveOrdinaryGenerator_of_combined F hu hOrtho J he ha₀ hSupport
      B C hBWave hB₀ hC hε hw hd

end QG.Scalar.Laboratory
