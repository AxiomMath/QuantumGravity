import QG.Scalar.Measurements.Stations.Recovery.StationBandCoherent
import QG.Scalar.Measurements.Stations.Recovery.StationBandTransfer

/-! Certified message and failure bounds from the factorized logical band reading. -/

noncomputable section
open scoped Classical BigOperators InnerProductSpace

open QG.ScalarModel QG.ScalarModel.Shares QG.Witness QG.Recognition QG.Scalar.Records
open QG.Canonical.StationRows

set_option autoImplicit false

namespace QG.Scalar.Measurements.Stations

/-- The exact product logical readout allows the coherent tail estimate to
transfer to the given checked decoder with the stated comparison cost. -/
theorem stationBandCertified {N : ℕ} {k : Scale N} {C : Encoder} {E : Code k C}
    {B : Hilbert} (D : Checked E B) (Φ : Pull k.Message B)
    (Ψ : Channel (Logical k) (Logical k))
    (A : Fin k.s → Channel (Register (StationBandBits k)) (Register (StationBandBits k)))
    {ε η : ℝ} (hε : 0 ≤ ε) (hs : Real.sqrt (2*ε) ≤ 1)
    (hA : ∀ j, ∀ x u : (Register (StationBandBits k)).E, ‖x‖ = 1 → ‖u‖ = 1 →
      ‖⟪x,(A j).pull (outer x u) u⟫_ℂ - 1‖ ≤ ε)
    (hΨ : let e := stationBandBits k
      ∀ i h a b : k.Places → Shares.String k.s,
        ⟪ket i, Ψ.pull (mu a b) (ket h)⟫_ℂ =
          ∏ j, ⟪ket (e i j), (A j).pull (mu (e a j) (e b j)) (ket (e h j))⟫_ℂ)
    (hcomp : ErrorLE (Φ ∘ D.inner.pull) (isometry (tensorRegisterIso E.outer) ∘ Ψ.pull) η) :
    let loss := (2 ^ k.s * Real.sqrt (2*ε) ^ (k.s / 80 + 1)) ^ 2 + η
    BellError (Φ ∘ D.message) loss ∧
      ∀ ρ : State k.Message, (ρ.read (Φ D.failed)).re ≤ loss := by
  obtain ⟨R,Z,S,V,term,hRead,hSum,hSmall,hNorm⟩ := stationBandCoherent E A hε hA
  have hUnit (a b : k.Places → Shares.String k.s) :
      Ψ.pull (mu a b) = isometry V (S.left.pull (mu a b)) := by
    apply op_ext_ket
    intro i h
    exact (hΨ i h a b).trans (hRead i h a b).symm
  have hPull (X : Op (Logical k)) : Ψ.pull X = isometry V (S.left.pull X) := by
    change Ψ.pull X = sandwich V.toContinuousLinearMap (S.left.pull X)
    rw [expand_mu X]
    simp only [map_sum, map_smul]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    exact congrArg (fun Y : Op (Logical k) => ⟪ket a, X (ket b)⟫_ℂ • Y) (hUnit a b)
  let P : Iso k.Message (Logical k) := tensorRegisterIso (η := k.Places) E.outer
  have hIdeal : isometry P ∘ Ψ.pull = isometry (V.comp P) ∘ S.left.pull := by
    funext X
    change sandwich P.toContinuousLinearMap (Ψ.pull X) =
      sandwich (V.comp P).toContinuousLinearMap (S.left.pull X)
    rw [hPull]
    apply operatorDiag
    intro x
    change ⟪x, sandwich P.toContinuousLinearMap
      (sandwich V.toContinuousLinearMap (S.left.pull X)) x⟫_ℂ =
      ⟪x, sandwich (V.comp P).toContinuousLinearMap (S.left.pull X) x⟫_ℂ
    rw [sandwichEntry P.toContinuousLinearMap, sandwichEntry V.toContinuousLinearMap,
      sandwichEntry (V.comp P).toContinuousLinearMap]
    rfl
  have hCompared : ErrorLE (Φ ∘ D.inner.pull) (isometry (V.comp P) ∘ S.left.pull) η := by
    rw [← hIdeal]
    exact hcomp
  exact station_checked_transfer D Φ S (V.comp P) term hSum hSmall
    ⟨Real.sqrt_nonneg _, hs⟩ (fun B _ => hNorm B) hCompared

end QG.Scalar.Measurements.Stations
