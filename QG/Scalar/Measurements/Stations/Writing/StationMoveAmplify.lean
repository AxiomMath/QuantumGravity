import QG.Scalar.Measurements.Stations.Writing.StationMoveBand
import QG.Scalar.Measurements.Stations.Writing.StationWeylIdle

/-! Amplify a matrix substitution to the same field with an arbitrary spectator. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Witness QG.Recognition
open private stationLeft_mul from QG.Scalar.Measurements.Stations.Writing.StationQuadratureReturn

set_option autoImplicit false

private theorem stationMoveAmplify_pull {H K Y : Hilbert} (D : Split H K Y)
    (U : Unitary H H) :
    let V := QG.Scalar.Integration.splitUnitary D U (LinearIsometryEquiv.refl ℂ _)
    D.left.pull (unitaryOp U) = unitaryOp V ∧
      D.left.pull (unitaryOp U.symm) = unitaryOp V.symm := by
  intro V
  have hPair (a : H.E) (b : K.E) : V (D.pair a b) = D.pair (U a) b :=
    QG.Scalar.Integration.splitUnitary_pair D U (LinearIsometryEquiv.refl ℂ _) a b
  constructor
  · apply onTotal (pairTotal D)
    rintro ⟨a, b⟩
    rw [D.first]
    exact (hPair a b).symm
  · apply onTotal (pairTotal D)
    rintro ⟨a, b⟩
    rw [D.first]
    change D.pair (U.symm a) b = V.symm (D.pair a b)
    apply V.injective
    rw [hPair, U.apply_symm_apply, V.apply_symm_apply]

/-- Conjugating on the installed split and then adjoining a spectator gives
the same operator as conjugating on the full split. -/
theorem stationMoveAmplify {H K Y V Z W : Hilbert} (J₀ : Split H K Y)
    (P : Split Y V Z) (Q : Split H W Z)
    (hQ : ∀ B : Op H, Q.left.pull B = P.left.pull (J₀.left.pull B))
    (U : Unitary H H) (A : Op Y) :
    P.left.pull (pullOp (QG.Scalar.Integration.splitUnitary J₀ U (LinearIsometryEquiv.refl ℂ _)).symm A) =
      pullOp (QG.Scalar.Integration.splitUnitary Q U (LinearIsometryEquiv.refl ℂ _)).symm (P.left.pull A) := by
  have hJ := stationMoveAmplify_pull J₀ U
  have hFull := stationMoveAmplify_pull Q U
  have hForward :
      P.left.pull (unitaryOp (QG.Scalar.Integration.splitUnitary J₀ U (LinearIsometryEquiv.refl ℂ _))) =
        unitaryOp (QG.Scalar.Integration.splitUnitary Q U (LinearIsometryEquiv.refl ℂ _)) := by
    rw [← hJ.1, ← hQ, hFull.1]
  have hBackward :
      P.left.pull (unitaryOp (QG.Scalar.Integration.splitUnitary J₀ U (LinearIsometryEquiv.refl ℂ _)).symm) =
        unitaryOp (QG.Scalar.Integration.splitUnitary Q U (LinearIsometryEquiv.refl ℂ _)).symm := by
    rw [← hJ.2, ← hQ, hFull.2]
  simp only [pullOp, LinearIsometryEquiv.symm_symm, ← stationLeft_mul, hForward, hBackward]

end QG.Scalar.Measurements.Stations
