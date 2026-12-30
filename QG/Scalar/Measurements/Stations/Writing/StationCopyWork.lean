import QG.Scalar.Measurements.Stations.Writing.StationCopyDrive

/-! Inserting the explicit drive or its explicit derivative, including the reverse prefix. -/

noncomputable section

open QG.ScalarModel QG.Boson QG.Witness QG.Recognition

namespace QG.Scalar.Measurements.Stations

open QG.Scalar.Evaporation.TerminalPhaseGraph (originalSectors)
open private stationLeft_mul from QG.Scalar.Measurements.Stations.Writing.StationQuadratureReturn
open private stationMoveAmplify_pull from QG.Scalar.Measurements.Stations.Writing.StationMoveAmplify

set_option autoImplicit false
set_option maxHeartbeats 1100000

variable {c : Constants} {x : Realized c} {K Y : Hilbert} {R : Split x.H K Y}
  {P : StationCopy x} {A B : Op Y} {U V : Unitary Y Y} {C D δ ε : ℝ}

/-- The shared installation is an isometric identification with the original
occupied column, also when the input is subnormalized. -/
theorem StationCopy.reached (P : StationCopy x)
    (h : StationColumnChange x R ((P.install R).left.pull A) B δ) (z : K.E) :
    ‖B (R.pair x.o z) - (P.install R).pair (A (R.pair x.o z)) P.z‖ ≤ δ * ‖z‖ := by
  rw [← (P.install R).first,P.initial]
  exact h.initial z

/-- Sum a family of insertions using the same installation as the
generators. In particular the coefficients may be envelope derivatives. -/
theorem stationCopyInsertion {α : Type} [Fintype α] (P : StationCopy x)
    (Q : α → StationCopy x) (G : α → Op Y) (z : α → ℂ) (C δ : α → ℝ)
    (hG : ∀ i, StationWeylCost (originalSectors x) R (G i) (C i))
    (hδ : ∀ i, StationColumnChange x R ((P.install R).left.pull (G i))
      (((Q i).install R).left.pull (G i)) (δ i)) :
    let A := ∑ i, z i • G i
    let B := stationCopyDrive R Q (fun i => z i • G i)
    StationWeylCost (originalSectors x) R A (∑ i, ‖z i‖ * C i) ∧
    StationColumnChange x R ((P.install R).left.pull A) B (∑ i, ‖z i‖ * δ i) := by
  refine ⟨StationWeylCost.sum _ _ _ (fun i _ => (hG i).smul (z i)),?_⟩
  simp only [stationCopyDrive,map_sum,map_smul]
  exact StationColumnChange.sum _ _ _ _ (fun i _ => (hδ i).smul (z i))

/-- A single explicit insertion at an arbitrary stop. The estimate
allows an earlier reached word before the prefix and its adjoint. -/
theorem StationCopy.work (P : StationCopy x)
    (hu : StationWeylCost (originalSectors x) R (unitaryOp U) C)
    (hU : StationColumnChange x R ((P.install R).left.pull (unitaryOp U)) (unitaryOp V) δ)
    (ha : StationWeylCost (originalSectors x) R A D)
    (hA : StationColumnChange x R ((P.install R).left.pull A) B ε) :
    StationColumnChange x R ((P.install R).left.pull (pullOp U A)) (pullOp V B)
      (‖B‖*δ + ε*(1+C) + δ*(1+C)*((‖A‖+D)*(1+C))) := by
  let J₀ := P.install R
  let W := stationPrefixIdleLift J₀ U
  have hw : J₀.left.pull (unitaryOp U) = unitaryOp W := (stationMoveAmplify_pull J₀ U).1
  have hw' : J₀.left.pull (unitaryOp U.symm) = unitaryOp W.symm := (stationMoveAmplify_pull J₀ U).2
  have hc := P.cost R hu
  have hd := P.cost R ha
  rw [hw] at hc hU
  have h := (hU.symm hc).mul (hA.mul hU hc) (hd.mul hc)
  rw [pullOp,pullOp,← stationLeft_mul,← stationLeft_mul,hw,hw',mul_assoc,mul_assoc]
  refine h.mono ?_
  have hC := hu.1
  have hD := ha.1
  have hε := hA.1
  have hδ := hU.1
  have hW := stationUnitaryNorm W
  have hN : ‖J₀.left.pull A‖ ≤ ‖A‖ := pullNorm J₀.left.toOperation A
  apply add_le_add
  · refine (mul_le_of_le_one_left (by positivity) (stationUnitaryNorm V.symm)).trans ?_
    gcongr
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    calc
      _ ≤ ‖A‖ * 1 + (D * 1 + ‖A‖ * C) := by
        refine add_le_add ((norm_mul_le _ _).trans ?_) ?_ <;> gcongr
      _ ≤ _ := by nlinarith only [mul_nonneg hD hC]

end QG.Scalar.Measurements.Stations
