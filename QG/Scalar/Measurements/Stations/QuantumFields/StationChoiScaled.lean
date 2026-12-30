import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateCompactAlphabet
import QG.Scalar.Measurements.Survey.Apparatus.FlatAccess
import QG.Scalar.Measurements.Stations.QuantumFields.StationChoiNormalize
import QG.Scalar.Measurements.Stations.QuantumFields.StationChoiRows

/-! Resolvent scaling and the residual for a finite family of Choi rows. -/

noncomputable section

open QG.ScalarModel

namespace QG.Scalar.Measurements.Stations

open private generatedStarAlgebra generatedStarAlgebra_coe from
  QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateCompactAlphabet
open private mem_generated_of_mem from QG.Scalar.Measurements.Survey.Apparatus.FlatAccess

set_option autoImplicit false

variable {H : Hilbert} {ι r : Type} [Fintype ι] [Fintype r]

/-- The common right multiplier for the rows, computed from their joint Gram operator. -/
def stationChoiScale (A : ι → r → Op H) : Op H :=
  (2 : ℝ) • stationWriterInv (stationChoiRows (fun i : ι × r => A i.1 i.2))

/-- The scaled rows and the residual have total adjoint square one, with each
leg in the generated algebra whenever the original entries belong to it. -/
theorem stationChoiScaled (A : ι → r → Op H) :
    let R := stationChoiScale A
    (∑ l, ∑ p, (A l p * R).adjoint * (A l p * R)) +
      (1 - R).adjoint * (1 - R) = 1 ∧
    ∀ M : Algebra H, (∀ l p, A l p ∈ generated M) →
      (∀ l p, A l p * R ∈ generated M) ∧ 1 - R ∈ generated M := by
  intro R
  let G := stationChoiRows (fun i : ι × r => A i.1 i.2)
  constructor
  · have hAll : G.adjoint.comp G ∈ generated (Set.univ : Algebra H) :=
      mem_generated_of_mem (Set.mem_univ _)
    have hUnit : (G.comp R).adjoint.comp (G.comp R) + (1 - R).adjoint * (1 - R) = 1 :=
      (stationChoiNormalize G Set.univ hAll).2
    have hRows : G.comp R = stationChoiRows (fun i : ι × r => A i.1 i.2 * R) := by
      simp only [G, stationChoiRows, ContinuousLinearMap.finsetSum_comp,
        ContinuousLinearMap.comp_assoc, ContinuousLinearMap.mul_def]
    rw [hRows, stationChoiRows_gram, Fintype.sum_prod_type] at hUnit
    exact hUnit
  · intro M hA
    rw [← generatedStarAlgebra_coe M] at hA ⊢
    let S := generatedStarAlgebra M
    have hGram : G.adjoint.comp G ∈ generated M := by
      rw [← generatedStarAlgebra_coe M]
      dsimp only [G]
      rw [stationChoiRows_gram]
      exact S.sum_mem fun i _ => S.mul_mem (S.star_mem' (hA i.1 i.2)) (hA i.1 i.2)
    have hR : R ∈ generated M := (stationChoiNormalize G M hGram).1
    rw [← generatedStarAlgebra_coe M] at hR
    exact ⟨fun l p => S.mul_mem (hA l p) hR, S.sub_mem S.one_mem hR⟩

end QG.Scalar.Measurements.Stations
