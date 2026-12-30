import QG.Scalar.Measurements.Stations.Readout.StationRowIdealPorts
import QG.Scalar.Measurements.Stations.Pulses.StationArrayMix
import QG.Scalar.Measurements.Stations.Pulses.StationOccupationPrefix

/-! Passive selection of the ideal word's output port directions. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Shares QG.Canonical.StationRows QG.Canonical.StationFlags
open QG.ScalarModel.Stations (groupAt)
open scoped Classical Matrix Matrix.Norms.L2Operator

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

open private passiveBlocks from QG.Scalar.Measurements.Stations.Readout.StationPassiveRadial
open private arrayRadialIndex arrayRadialMatrix
  from QG.Scalar.Measurements.Stations.Pulses.StationArrayMix
open private stationWriterGroups_disjoint
  from QG.Scalar.Measurements.Stations.Pulses.StationOccupationPrefix

private theorem idealSelected_one {ι : Type} (d₁ d₂ : DecidableEq ι) :
    (letI := d₁; (1 : Matrix ι ι ℝ)) = (letI := d₂; (1 : Matrix ι ι ℝ)) := by
  cases Subsingleton.elim d₁ d₂
  rfl

private theorem idealSelected_unmix {N : ℕ} {k : Scale N} (A : Layout k) (Q : Mask)
    (i : k.Ports) (hi : i.2.2 ∈ Q) (j : A.Ports) :
    A.unmixCoeff Q (A.writtenPort i) j = stationArrayMixMatrix A j i := by
  have hFibre :
      ((j.1.2,j.2) : Fin k.cols × Fin k.s × Fin 5) = (i.1.2,i.2) ↔
        i.1.2 = j.1.2 ∧ i.2 = j.2 := by
    rw [Prod.mk.injEq, eq_comm (a := j.1.2), eq_comm (a := j.2)]
  simp only [Layout.unmixCoeff, Layout.writtenPort, hi, ite_true, stationArrayMixMatrix,
    arrayRadialMatrix, Matrix.submatrix_apply, id_eq, passiveBlocks, arrayRadialIndex,
    Equiv.coe_fn_mk, hFibre]

/-- Each selected reader direction recovers its corresponding writer stock column. -/
theorem stationRowIdealSelected {N : ℕ} {k : Scale N} (A : Layout k) (Q : Mask)
    {α γ : Type} [Fintype α] [Fintype γ]
    (X : Matrix (AxisIndex γ) (AxisIndex α) ℝ)
    (Z₀ : Matrix (AxisIndex γ) (AxisIndex k.Ports) ℝ)
    (Z₁ : Matrix (AxisIndex γ) (AxisIndex A.Ports) ℝ)
    (u : Matrix (AxisIndex α) (AxisIndex k.Ports) ℝ)
    (v : Matrix (AxisIndex α) (AxisIndex A.Ports) ℝ)
    (hX : symplecticAdjoint X * X = 1) (hZ₀ : symplecticAdjoint Z₀ * Z₀ = 1)
    (hZ₁ : symplecticAdjoint Z₁ * Z₁ = 1)
    (hXZ₀ : symplecticAdjoint X * Z₀ = 0) (hXZ₁ : symplecticAdjoint X * Z₁ = 0)
    (hu : symplecticAdjoint u * u = 1) (hv : symplecticAdjoint v * v = 1)
    (hMix : ∀ i s, A.selected (fun j => v.col (j,s)) i = u.col (i,s))
    (l : List (Group k A.rows)) (hd : l.Pairwise (fun i j => Disjoint (A.group i) (A.group j))) :
    let W := stationRowExchangeWord X Z₀ u (fun j => groupAt k j none)
      (List.ofFn (fun j : Fin k.s => j)) * stationRowExchangeWord X Z₁ v A.group l
    ∀ i : k.Ports, i.2.2 ∈ Q → (∀ r, (i.2.1,i.2.2,r) ∈ l) → ∀ s : Bool,
      (∑ j : A.Ports, A.unmixCoeff Q (A.writtenPort i) j • (W *ᵥ Z₁.col (j,s))) =
        Z₀.col (i,s) := by
  intro W i hi hr s
  let groups := List.ofFn (fun j : Fin k.s => j)
  let ports := fun j => groupAt k j none
  let W₀ := stationRowExchangeWord X Z₀ u ports groups
  let W₁ := stationRowExchangeWord X Z₁ v A.group l
  have hDisjoint : groups.Pairwise (fun j j' => Disjoint (ports j) (ports j')) :=
    List.pairwise_ofFn.mpr (fun _ _ h => stationWriterGroups_disjoint k h.ne)
  have hWriter := (stationRowIdealPorts X Z₀ u hX
    (by exact hZ₀.trans (idealSelected_one _ _)) hXZ₀
    (by exact hu.trans (idealSelected_one _ _))
    ports groups hDisjoint).1
  have hReader := (stationRowIdealPorts X Z₁ v hX
    (by exact hZ₁.trans (idealSelected_one _ _)) hXZ₁
    (by exact hv.trans (idealSelected_one _ _))
    A.group l hd).1
  have hSupport (j : A.Ports) (hj : A.unmixCoeff Q (A.writtenPort i) j ≠ 0) :
      ∃ g ∈ l, j ∈ A.group g := by
    have hFibre : i.1.2 = j.1.2 ∧ i.2 = j.2 := by
      by_contra h
      exact hj (by simp only [Layout.unmixCoeff, Layout.writtenPort, hi, ite_true, ite_eq_right h])
    refine ⟨(i.2.1,i.2.2,j.1.1),hr j.1.1,(A.mem_group _ _).2 ?_⟩
    exact ⟨(congrArg Prod.fst hFibre.2).symm, (congrArg Prod.snd hFibre.2).symm, rfl⟩
  change (∑ j : A.Ports, A.unmixCoeff Q (A.writtenPort i) j • ((W₀ * W₁) *ᵥ Z₁.col (j,s))) =
    Z₀.col (i,s)
  calc
    _ = ∑ j : A.Ports, A.unmixCoeff Q (A.writtenPort i) j • (W₀ *ᵥ (X *ᵥ v.col (j,s))) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : A.unmixCoeff Q (A.writtenPort i) j = 0
      · simp only [hj, zero_smul]
      · rw [← Matrix.mulVec_mulVec]
        change A.unmixCoeff Q (A.writtenPort i) j • (W₀ *ᵥ (W₁ *ᵥ Z₁.col (j,s))) = _
        rw [(hReader (j,s) (hSupport j hj)).1]
    _ = W₀ *ᵥ (X *ᵥ u.col (i,s)) := by
      simp only [idealSelected_unmix A Q i hi, ← Matrix.mulVec_smul, ← Matrix.mulVec_sum,
        stationArrayMixMatrix_selected, hMix]
    _ = Z₀.col (i,s) := by
      obtain ⟨j,hj⟩ := stationWriterGroups_cover k i
      exact (hWriter (i,s) ⟨j,by simp [groups,List.mem_ofFn],hj⟩).2

end QG.Scalar.Measurements.Stations
