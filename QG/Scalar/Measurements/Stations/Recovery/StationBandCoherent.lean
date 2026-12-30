import QG.Scalar.Measurements.Stations.Recovery.StationBandDilation
import QG.Scalar.Measurements.Stations.Recovery.StationTensorExpand
import QG.Scalar.Measurements.Stations.Recovery.StationTensorRead
import QG.Scalar.Measurements.Stations.Recovery.StationBandSmall

/-! Coherent tensor dilations of band readings and their encoded error columns. -/

noncomputable section
open scoped Classical BigOperators InnerProductSpace

open QG.ScalarModel QG.ScalarModel.Shares QG.Witness QG.Recognition QG.Scalar.Records
open QG.Canonical.StationRows

set_option autoImplicit false

namespace QG.Scalar.Measurements.Stations

/-- Assemble the band measurements before applying the outer code, while the
encoded subset terms retain the support and norm bounds for the correction. -/
theorem stationBandCoherent {N : ℕ} {k : Scale N} {C : Encoder} (E : Code k C)
    (A : Fin k.s → Channel (Register (StationBandBits k)) (Register (StationBandBits k)))
    {ε : ℝ} (hε : 0 ≤ ε)
    (hA : ∀ j, ∀ x u : (Register (StationBandBits k)).E, ‖x‖ = 1 → ‖u‖ = 1 →
      ‖⟪x,(A j).pull (outer x u) u⟫_ℂ - 1‖ ≤ ε) :
    let e := stationBandBits k
    ∃ (R Z : Hilbert) (S : Split (Logical k) R Z) (V : Iso (Logical k) Z)
      (term : Finset (Fin k.s) → Between k.Message Z),
      (∀ i h a b : k.Places → Shares.String k.s,
        ⟪ket i, isometry V (S.left.pull (mu a b)) (ket h)⟫_ℂ =
          ∏ j, ⟪ket (e i j), (A j).pull (mu (e a j) (e b j)) (ket (e h j))⟫_ℂ) ∧
      (∑ B, term B) = (V.comp (tensorRegisterIso E.outer)).toContinuousLinearMap ∧
      (∀ B : Finset (Fin k.s), B.card ≤ k.s / 80 →
        term B ∈ Submodule.span ℂ (stationBoundedErrorColumns E S)) ∧
      ∀ B, ‖term B‖ ≤ Real.sqrt (2*ε) ^ B.card := by
  intro e
  let _ : Nonempty (StationBandBits k) := ⟨fun _ _ => 0⟩
  choose n U z hBand using fun j : Fin k.s => stationBandDilation (A j) hε (hA j)
  let F (j : Fin k.s) := registerSplit (Equiv.refl (StationBandBits k × Fin (n j)))
  let W (j : Fin k.s) := pairWith (F j) (z j)
  have hW (j : Fin k.s) : ‖W j‖ ≤ 1 := (hBand j).2.1
  have hDiff (j : Fin k.s) :
      ‖(U j).toContinuousLinearMap - W j‖ ≤ Real.sqrt (2*ε) := (hBand j).2.2
  obtain ⟨T,tensorTerm,hT,hSum,hTerms⟩ :=
    stationTensorExpand e n (fun j => (U j).toContinuousLinearMap) W
      (Real.sqrt_nonneg _) hW hDiff
  obtain ⟨V,hV,hRead⟩ := stationTensorRead e n U T hT
  let I := k.Places → Shares.String k.s
  let P := ∀ j, Fin (n j)
  let R := Register P
  let Z := Register (I × P)
  let S := registerSplit (Equiv.refl (I × P))
  let outerCode : Iso k.Message (Logical k) := tensorRegisterIso (η := k.Places) E.outer
  let term (B : Finset (Fin k.s)) : Between k.Message Z :=
    (tensorTerm B).comp outerCode.toContinuousLinearMap
  refine ⟨R,Z,S,V,term,?_,?_,?_,?_⟩
  · intro i h a b
    refine (hRead i h a b).trans ?_
    apply Finset.prod_congr rfl
    intro j _
    rw [(hBand j).1 (mu (e a j) (e b j))]
  · apply ContinuousLinearMap.ext
    intro x
    change (∑ B, term B) x = V (outerCode x)
    rw [sum_apply]
    change (∑ B, tensorTerm B (outerCode x)) = V (outerCode x)
    rw [← sum_apply, hSum, ← hV]
    rfl
  · intro B hB
    exact stationBandSmall E B hB n
      (fun j => if j ∈ B then (U j).toContinuousLinearMap - W j else W j) z
      (fun j hj => ite_eq_right hj) (tensorTerm B) (hTerms B).2
  · intro B
    exact ((tensorTerm B).opNorm_comp_le outerCode.toContinuousLinearMap).trans
      ((mul_le_of_le_one_right (norm_nonneg _) outerCode.norm_toContinuousLinearMap_le).trans
        (hTerms B).1)

end QG.Scalar.Measurements.Stations
