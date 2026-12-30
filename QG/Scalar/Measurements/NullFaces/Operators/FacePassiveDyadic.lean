import QG.Scalar.Measurements.NullFaces.Operators.FaceDyadicEnergy
import QG.Scalar.Measurements.NullFaces.Operators.FacePassiveCut

/-! The canonical physical entry cut stays inside the combined dyadic cut along the path. -/

noncomputable section

open MeasureTheory
open scoped Classical InnerProductSpace

namespace QG.Scalar.Laboratory

open QG.ScalarModel QG.Boson QG.Recognition

variable {H Y : Hilbert} {hbar R : ℝ} {ι : Type} {u : ι → Amp} {s : Finset ι}

private theorem faceStepEnergy_vacuumLaw (F : Fock H hbar) {e : Space3 → ℝ} (he : Measurable e) :
    (faceStepEnergy F he).law F.o = Measure.dirac 0 := by
  let A := faceStepEnergy F he
  let := A.finite F.o
  change A.law F.o = Measure.dirac 0
  apply Measure.ext_of_charFun
  ext t
  have hPhase : faceStepPhase e t 0 = 0 := by
    funext k
    simp [faceStepPhase]
  have hVacuum : A.bounded (wave t) F.o = F.o := by
    change (faceStepEnergy F he).bounded (wave t) (F.expVec 0) = F.expVec 0
    rw [faceStepEnergy_exp F he t zero_amplitude, hPhase]
  rw [← waveChar, ← waveChar, ← boundedDiag A (waveBB t), hVacuum, vacuum_unit, integral_dirac]
  simp [wave]

theorem facePassiveDyadic_exists (F : Fock H hbar) (hu : ∀ i, Amplitude (u i))
    (hOrtho : ∀ i j, pairAmp (u i) (u j) = if i = j then 1 else 0)
    (J : Split H (faceSelectedFock F u s) Y) (hh : 0 ≤ hbar) (hR : 0 < R)
    (m : s → ℤ)
    (hBand : ∀ i : s, ∀ᵐ k ∂volume,
      hbar * ‖k‖ ∉ Set.Ioc (R * (2 : ℝ) ^ (m i - 1)) (R * (2 : ℝ) ^ (m i)) → u i k = 0) :
    ∃ (B : Spectrum (faceSelectedFock F u s)) (C : Spectrum Y),
      (∀ c : s → ℂ, B.law (faceSelectedExp F u s c) =
        (faceStepEnergy F (faceDyadicSymbol_measurable hbar R)).law (F.expVec (faceModeWave u s c))) ∧
      (∀ v a, C.law (J.pair v a) = faceCombinedLaw
        (faceStepEnergy F (faceDyadicSymbol_measurable hbar R)) B v a) ∧
      (B.law (faceSelectedVacuum F u s) = Measure.dirac 0) ∧
      (∀ v, C.law (faceAuxiliaryInput F J v) =
        (faceStepEnergy F (faceDyadicSymbol_measurable hbar R)).law v) ∧
      (∀ θ (E : Set ℝ), MeasurableSet E → ∀ v : Y.E,
        C.P E (facePassivePath F hu hOrtho J θ v) = facePassivePath F hu hOrtho J θ (C.P E v)) ∧
      ∀ θ D (v : H.E),
        let z := faceAuxiliaryInput F J (F.energy.P (Set.Iic D) v)
        C.P (Set.Iic (2 * D)) (facePassivePath F hu hOrtho J θ z) =
          facePassivePath F hu hOrtho J θ z := by
  let he := faceDyadicSymbol_measurable hbar R
  let A := faceStepEnergy F he
  have hSupport (i : s) : ∀ᵐ k ∂volume,
      faceDyadicSymbol hbar R k ≠ R * (2 : ℝ) ^ (m i) → u i k = 0 := by
    filter_upwards [hBand i] with k hk h
    exact hk fun hMem => h (faceDyadicRound_band hR (m i) hMem)
  obtain ⟨B, C, hAux, hCombined, _, hComm⟩ := facePassiveStepEnergy_exists F hu hOrtho J he hSupport
  have hVac : B.law (faceSelectedVacuum F u s) = Measure.dirac 0 := by
    rw [faceSelectedVacuum, hAux, faceModeWave_zero]
    exact faceStepEnergy_vacuumLaw F he
  have hEntryLaw (v : H.E) : C.law (faceAuxiliaryInput F J v) = A.law v := by
    change C.law (J.pair v (faceSelectedVacuum F u s)) = A.law v
    let := A.finite v
    have hAdd : Measurable (fun p : ℝ × ℝ => p.1 + p.2) := by fun_prop
    rw [hCombined, faceCombinedLaw, hVac, Measure.prod_dirac, Measure.map_map hAdd
      measurable_prodMk_right]
    rw [show (fun p : ℝ × ℝ => p.1 + p.2) ∘ (fun x : ℝ => (x, 0)) = id by
      funext y
      exact add_zero y, Measure.map_id]
  refine ⟨B, C, hAux, hCombined, hVac, hEntryLaw, hComm, fun θ D v => ?_⟩
  let x := F.energy.P (Set.Iic D) v
  let z := faceAuxiliaryInput F J x
  change C.P (Set.Iic (2 * D)) (facePassivePath F hu hOrtho J θ z) = _
  rw [hComm θ _ measurableSet_Iic z]
  congr 1
  apply projectionFixed C measurableSet_Iic
  rw [hEntryLaw, ae_iff]
  apply (lawZero A measurableSet_Iic.compl x).mpr
  have hCut : A.P (Set.Iic (2 * D)) x = x := faceDyadicEnergy_entryCut F hh hR D v
  have hEmpty : A.P ∅ x = 0 := (lawZero A MeasurableSet.empty x).mp (measure_empty (μ := A.law x))
  calc
    A.P (Set.Iic (2 * D))ᶜ x =
        A.P (Set.Iic (2 * D))ᶜ (A.P (Set.Iic (2 * D)) x) :=
      congrArg (A.P (Set.Iic (2 * D))ᶜ) hCut.symm
    _ = A.P ((Set.Iic (2 * D))ᶜ ∩ Set.Iic (2 * D)) x := by
      rw [A.inter _ _ measurableSet_Iic.compl measurableSet_Iic, mul_apply_eq_comp]
    _ = 0 := by rwa [Set.compl_inter_self]

end QG.Scalar.Laboratory
