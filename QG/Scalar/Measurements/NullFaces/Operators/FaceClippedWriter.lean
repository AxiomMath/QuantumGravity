import QG.Scalar.Measurements.NullFaces.Operators.FaceClippedEntry
import QG.Scalar.Measurements.NullFaces.Operators.FaceClippedSwapComparison
import QG.Scalar.Measurements.NullFaces.Operators.FaceClippedWeyl

/-! Apply the clipped graph comparison to the native retained writer column. -/

noncomputable section
open scoped Classical InnerProductSpace

namespace QG.Scalar.Laboratory

open QG.ScalarModel QG.Boson QG.Recognition QG.Witness

variable {H Y : Hilbert} {hbar : ℝ} {ι μ : Type} {u : ι → Amp} {s : Finset ι}

set_option maxHeartbeats 500000 in
def facePassiveUnusedMode_of_clippedGenerator
    (F : Fock H hbar) (hu : ∀ i, Amplitude (u i))
    (hOrtho : ∀ i j, pairAmp (u i) (u j) = if i = j then 1 else 0)
    (J : Split H (faceSelectedFock F u s) Y) (A₀ : Between H (joint H ℕ)) (hA₀ : ‖A₀‖ ≤ 1)
    (C : Spectrum Y) {D : ℝ} (hD : 0 ≤ D) (v : (joint H ℕ).E) (hv : ‖v‖ ≤ 1)
    (terms : Finset μ) (left : μ → Spectrum H) (right : μ → Spectrum (faceSelectedFock F u s))
    (coeff : μ → ℝ) (W : Set (Unitary H H))
    (hEntries : ∀ j, faceWriterEntry A₀ j ∈ generated (unitaryOp '' W))
    (hWeyl : ∀ i ∈ terms, ∀ U ∈ W, ∀ t, Commute ((left i).bounded (wave t)) (unitaryOp U))
    (hComm : ∀ θ E, MeasurableSet E → ∀ v : Y.E,
      C.P E (facePassivePath F hu hOrtho J θ v) = facePassivePath F hu hOrtho J θ (C.P E v))
    (hEntry : ∀ θ D' (x : H.E),
      let z := faceAuxiliaryInput F J (F.energy.P (Set.Iic D') x)
      C.P (Set.Iic (2 * D')) (facePassivePath F hu hOrtho J θ z) =
        facePassivePath F hu hOrtho J θ z)
    {η : ℝ} (hη : 0 ≤ η)
    (G : FaceFixedCutSwapGenerator (facePassivePath F hu hOrtho J) (C.P (Set.Iic (2 * D)))
      (fun n => faceClippedGenerator J terms left right coeff n) η) :
    FaceUnusedModeComparison (H := H) (K := joint H ℕ) A₀ F.o (amplify ℕ (F.energy.P (Set.Iic D)) v)
      (amplify ℕ (faceFamilyOccupation F u s)) ((Real.pi / 2) * η) := by
  let Q := F.energy.P (Set.Iic D)
  let z := amplify ℕ Q v
  have hQ : IsStarProjection Q := ⟨by
    change Q * Q = Q
    simpa only [Set.inter_self] using
      (F.energy.inter (Set.Iic D) (Set.Iic D) measurableSet_Iic measurableSet_Iic).symm,
    F.energy.symm _ measurableSet_Iic⟩
  have hZ : ‖z‖ ≤ 1 := by
    have hb : ‖amplify ℕ Q‖ ≤ 1 := (amplifyBound ℕ Q).trans (hQ.norm_le _)
    exact (((amplify ℕ Q).le_opNorm v).trans
      (mul_le_of_le_one_left (norm_nonneg v) hb)).trans hv
  obtain ⟨ho, hz⟩ := faceClippedEntry_sameCut F hu hOrtho J C hEntry hD v
  have hWriter (i : μ) (hi : i ∈ terms) (j : ℕ) (E : Set ℝ) (hE : MeasurableSet E) :
      Commute (faceWriterEntry A₀ j) ((left i).P E) :=
    faceReplacingCuts_of_weyl (left i) W (faceWriterEntry A₀ j) (hEntries j) (hWeyl i hi) E hE
  exact facePassiveUnusedModeComparison F J hu hOrtho A₀ hA₀ z ((Real.pi / 2) * η)
    (facePassiveClipped_exists F hu hOrtho J A₀ C (2 * D) z hZ terms left right coeff
      hWriter hComm ho hz hη G)

end QG.Scalar.Laboratory
