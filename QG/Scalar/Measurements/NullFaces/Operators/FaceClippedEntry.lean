import QG.Scalar.Measurements.NullFaces.Operators.FacePassiveDyadic
import QG.Scalar.Measurements.NullFaces.Operators.FacePassiveGroup
import QG.Scalar.Measurements.NullFaces.Operators.FacePassiveUnusedComparison

/-! Put both canonical comparison columns into the same checked dyadic cut. -/

noncomputable section
open scoped Classical InnerProductSpace

namespace QG.Scalar.Laboratory

open QG.ScalarModel QG.Boson QG.Recognition QG.Witness

variable {H Y : Hilbert} {hbar : ℝ} {ι : Type} {u : ι → Amp} {s : Finset ι}

theorem faceClippedEntry_sameCut
    (F : Fock H hbar) (hu : ∀ i, Amplitude (u i))
    (hOrtho : ∀ i j, pairAmp (u i) (u j) = if i = j then 1 else 0)
    (J : Split H (faceSelectedFock F u s) Y) (C : Spectrum Y)
    (hEntry : ∀ θ D (x : H.E),
      let z := faceAuxiliaryInput F J (F.energy.P (Set.Iic D) x)
      C.P (Set.Iic (2 * D)) (facePassivePath F hu hOrtho J θ z) =
        facePassivePath F hu hOrtho J θ z)
    {D : ℝ} (hD : 0 ≤ D) (v : (joint H ℕ).E) :
    C.P (Set.Iic (2 * D)) (faceAuxiliaryInput F J F.o) = faceAuxiliaryInput F J F.o ∧
      ∀ j, C.P (Set.Iic (2 * D))
        (faceAuxiliaryOutput F J (amplify ℕ (F.energy.P (Set.Iic D)) v) j) =
        faceAuxiliaryOutput F J (amplify ℕ (F.energy.P (Set.Iic D)) v) j := by
  have hPhysicalVacuum : F.energy.P (Set.Iic D) F.o = F.o := by
    have hVac : F.energy.P {0} F.o = F.o := projectGround _ _ (vacuum_energy F)
    have hSub : ({0} : Set ℝ) ⊆ Set.Iic D := by simpa using hD
    have hI := F.energy.inter (Set.Iic D) {0} measurableSet_Iic (measurableSet_singleton _)
    rw [Set.inter_eq_right.mpr hSub] at hI
    have h := DFunLike.congr_fun hI F.o
    change F.energy.P {0} F.o = F.energy.P (Set.Iic D) (F.energy.P {0} F.o) at h
    simpa only [hVac] using h.symm
  have hFixed (x : H.E) : C.P (Set.Iic (2 * D))
      (faceAuxiliaryInput F J (F.energy.P (Set.Iic D) x)) =
      faceAuxiliaryInput F J (F.energy.P (Set.Iic D) x) := by
    have h := hEntry 0 D x
    rw [facePassivePath_zero F hu hOrtho J] at h
    exact h
  constructor
  · simpa only [hPhysicalVacuum] using hFixed F.o
  · intro j
    exact hFixed (v j)

end QG.Scalar.Laboratory
