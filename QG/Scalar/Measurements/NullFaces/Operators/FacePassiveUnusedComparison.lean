import QG.Scalar.Measurements.NullFaces.Operators.FacePassiveUnusedSwap
import QG.Scalar.Measurements.NullFaces.Operators.FaceAuxiliaryWriter
import QG.Scalar.Measurements.NullFaces.Operators.FaceUnusedSwap

/-! Exact swap data on the original input and its entire reached writer column. -/

noncomputable section

open QG.ScalarModel QG.Boson QG.Recognition QG.Witness
open scoped Classical InnerProductSpace

namespace QG.Scalar.Laboratory

variable {H Y : Hilbert} {hbar : ℝ} {ι : Type} {u : ι → Amp} {s : Finset ι}

private def faceAuxiliaryAmplifyIso (U : Iso H Y) : Iso (joint H ℕ) (joint Y ℕ) where
  toLinearMap := (amplify ℕ U.toContinuousLinearMap).toLinearMap
  norm_map' v := by
    apply le_antisymm
    · exact lp.norm_mono (by norm_num) (fun i => (U.norm_map (v i)).le)
    · exact lp.norm_mono (by norm_num) (fun i => (U.norm_map (v i)).ge)

private def faceAuxiliaryAmplifyUnitary (U : Unitary Y Y) : Unitary (joint Y ℕ) (joint Y ℕ) :=
  LinearIsometryEquiv.ofSurjective (faceAuxiliaryAmplifyIso U.toLinearIsometry) (by
    intro v
    refine ⟨faceAuxiliaryAmplifyIso U.symm.toLinearIsometry v, lp.ext (funext fun j => ?_)⟩
    exact U.apply_symm_apply (v j))

variable (F : Fock H hbar) (J : Split H (faceSelectedFock F u s) Y)

def faceAuxiliaryOutput : Iso (joint H ℕ) (joint Y ℕ) :=
  faceAuxiliaryAmplifyIso (faceAuxiliaryInput F J)

def faceAuxiliaryColumnNonvacuum : Op (joint Y ℕ) :=
  amplify ℕ (faceAuxiliaryNonvacuum F J)

variable (hu : ∀ i, Amplitude (u i))
  (hOrtho : ∀ i j, pairAmp (u i) (u j) = if i = j then 1 else 0)

def facePassiveColumnSwap : Unitary (joint Y ℕ) (joint Y ℕ) :=
  faceAuxiliaryAmplifyUnitary (facePassiveUnusedSwap F hu hOrtho J)

theorem faceAuxiliaryColumnInitiallyVacuum (v : (joint H ℕ).E) :
    faceAuxiliaryColumnNonvacuum F J (faceAuxiliaryOutput F J v) = 0 :=
  lp.ext (funext fun j => faceAuxiliaryInitiallyVacuum F J (v j))

theorem facePassiveColumnSwap_transfer (v : (joint H ℕ).E) :
    faceAuxiliaryColumnNonvacuum F J (facePassiveColumnSwap F J hu hOrtho (faceAuxiliaryOutput F J v)) =
      facePassiveColumnSwap F J hu hOrtho (faceAuxiliaryOutput F J
        (amplify ℕ (faceFamilyOccupation F u s) v)) :=
  lp.ext (funext fun j => facePassiveUnusedSwap_transfer F hu hOrtho J (v j))

theorem faceAuxiliaryWriter_onVacuum (A₀ : Between H (joint H ℕ)) (v : H.E) :
    faceAuxiliaryWriter J A₀ (faceAuxiliaryInput F J v) = faceAuxiliaryOutput F J (A₀ v) :=
  faceAuxiliaryWriter_pair J A₀ v (faceSelectedVacuum F u s)

/-- All exact ingredients of the writer comparison are supplied by the
passive swap and the auxiliary tensor identity. The clipped graph estimate
is the remaining premise in this constructor. -/
def facePassiveUnusedModeComparison (A₀ : Between H (joint H ℕ)) (hA₀ : ‖A₀‖ ≤ 1)
    (z : (joint H ℕ).E) (γ : ℝ)
    (hClipped : ∀ κ > 0, ∃ (S' : Unitary Y Y) (U' : Unitary (joint Y ℕ) (joint Y ℕ)),
      (∀ x, U' (faceAuxiliaryWriter J A₀ x) = faceAuxiliaryWriter J A₀ (S' x)) ∧
      FaceSwapGraphBound (facePassiveUnusedSwap F hu hOrtho J) S'
        (facePassiveColumnSwap F J hu hOrtho) U'
        (faceAuxiliaryInput F J F.o) (faceAuxiliaryOutput F J z) (γ + κ)) :
    FaceUnusedModeComparison (H := H) (K := joint H ℕ) A₀ F.o z
      (amplify ℕ (faceFamilyOccupation F u s)) γ where
  InputAux := Y
  OutputAux := joint Y ℕ
  input := faceAuxiliaryInput F J
  output := faceAuxiliaryOutput F J
  extendedWriter := faceAuxiliaryWriter J A₀
  extendedContractive := (faceAuxiliaryWriter_bound J A₀).trans hA₀
  extendedOnVacuum := faceAuxiliaryWriter_onVacuum F J A₀
  inputSwap := facePassiveUnusedSwap F hu hOrtho J
  outputSwap := facePassiveColumnSwap F J hu hOrtho
  inputVacuumFixed := facePassiveUnusedSwap_vacuum F hu hOrtho J
  auxiliaryNonvacuum := faceAuxiliaryColumnNonvacuum F J
  auxiliaryContractive := (amplifyBound ℕ _).trans ((faceAuxiliaryNonvacuum_projection F J).norm_le _)
  auxiliaryInitiallyVacuum := faceAuxiliaryColumnInitiallyVacuum F J
  occupationTransfer := facePassiveColumnSwap_transfer F J hu hOrtho
  clipped := hClipped

end QG.Scalar.Laboratory
