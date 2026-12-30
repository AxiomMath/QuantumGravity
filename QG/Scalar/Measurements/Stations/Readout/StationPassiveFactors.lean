import QG.Scalar.Measurements.Stations.Readout.StationPassiveCoherent
import QG.Scalar.Measurements.Stations.Readout.StationPassiveRadial
import QG.Scalar.Measurements.Stations.Recovery.StationSurvivorFactor
import QG.Scalar.Integration.Operations.Admission

/-! Separate all selected occupations from all flags and untouched equipment. -/

noncomputable section
open scoped Classical InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Shares QG.Recognition QG.Witness QG.Canonical.StationRows
open QG.Scalar.Records
open QG.Scalar.Integration (splitUnitary splitUnitary_pair)
open private stationColumns_total from QG.Scalar.Measurements.Stations.QuantumFields.StationExchangeColumns

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {N : ℕ} {k : Scale N} (A : Layout k) (Q : Mask)

abbrev StationPassiveRest := ({i : A.Ports // ¬A.inMask Q i} → ℕ) × (A.Keys → Bool)

def stationPassiveIndex :
    RegisterIndex A ≃ (StationPassivePorts A Q →₀ ℕ) × StationPassiveRest A Q :=
  (Equiv.prodCongr
    ((Equiv.piEquivPiSubtypeProd (fun i => A.inMask Q i) (fun _ => ℕ)).trans
      (Equiv.prodCongr Finsupp.equivFunOnFinite.symm (Equiv.refl _))) (Equiv.refl _)).trans
    (Equiv.prodAssoc _ _ _)

abbrev stationPassiveRestrict (a : A.Ports → ℕ) : StationPassivePorts A Q → ℕ :=
  fun i => a i.val

abbrev stationPassiveOther (a : A.Ports → ℕ) (y : A.Keys → Bool) : StationPassiveRest A Q :=
  (fun i => a i.val, y)

theorem stationPassiveOther_eq (a b : A.Ports → ℕ) (y z : A.Keys → Bool) :
    stationPassiveOther A Q a y = stationPassiveOther A Q b z ↔
      (∀ i, ¬ A.inMask Q i → a i = b i) ∧ y = z := by
  rw [Prod.ext_iff]
  refine and_congr_left' ⟨fun h i hi => congrFun h ⟨i,hi⟩, fun h => funext fun i => h i.val i.property⟩

theorem stationPassiveRestrict_update (a : A.Ports → ℕ) (i : StationPassivePorts A Q) (m : ℕ) :
    stationPassiveRestrict A Q (changeNumber a i.val m) =
      changeNumber (stationPassiveRestrict A Q a) i m := by
  funext j
  by_cases h : j = i
  · subst j
    simp [changeNumber]
  · have hj : j.val ≠ i.val := fun he => h (Subtype.ext he)
    simp only [changeNumber, stationPassiveRestrict, Function.update, dite_eq_right hj, dite_eq_right h]

theorem stationPassiveRestrict_update_off (a : A.Ports → ℕ) (i : A.Ports)
    (hi : ¬ A.inMask Q i) (m : ℕ) :
    stationPassiveRestrict A Q (changeNumber a i m) = stationPassiveRestrict A Q a := by
  funext j
  simp [changeNumber, show j.val ≠ i from fun h => hi (h ▸ j.property)]

theorem stationPassiveOther_update (a : A.Ports → ℕ) (y : A.Keys → Bool)
    (i : StationPassivePorts A Q) (m : ℕ) :
    stationPassiveOther A Q (changeNumber a i.val m) y = stationPassiveOther A Q a y := by
  apply Prod.ext
  · change (fun j : {j : A.Ports // ¬ A.inMask Q j} => changeNumber a i.val m j.val) =
      fun j => a j.val
    funext j
    simp [changeNumber, show j.val ≠ i.val from fun h => j.property (h.symm ▸ i.property)]
  · rfl

variable {A Q} {B : Hilbert} {ports : Columns B (RegisterIndex A)}

abbrev StationPassiveFactor (ports : Columns B (RegisterIndex A)) :=
  StationColumnFactor ports (stationPassiveIndex A Q)

theorem stationPassive_column (F : StationPassiveFactor (Q := Q) ports)
    (a : A.Ports → ℕ) (y : A.Keys → Bool) (u : ports.rem.E) :
    F.split.pair (stationPassiveBasis (stationPassiveRestrict A Q a))
      (F.restSplit.pair (stationCountBasis _ (stationPassiveOther A Q a y)) u) = ports.V (a,y) u :=
  F.column (a,y) u

/-- Lift the selected unitary with the identity on all other equipment. -/
def stationPassiveLift (F : StationPassiveFactor (Q := Q) ports)
    (U : Unitary (StationPassiveNumber (StationPassivePorts A Q))
      (StationPassiveNumber (StationPassivePorts A Q))) : Unitary B B :=
  splitUnitary F.split U (LinearIsometryEquiv.refl ℂ F.rest.E)

theorem stationPassiveLift_op (F : StationPassiveFactor (Q := Q) ports)
    (U : Unitary (StationPassiveNumber (StationPassivePorts A Q))
      (StationPassiveNumber (StationPassivePorts A Q))) :
    unitaryOp (stationPassiveLift F U) = F.split.left.pull (unitaryOp U) := by
  apply onTotal (pairTotal F.split)
  rintro ⟨v,u⟩
  exact (splitUnitary_pair F.split U (LinearIsometryEquiv.refl ℂ F.rest.E) v u).trans
    (F.split.first (unitaryOp U) v u).symm

theorem stationPassiveLift_entry (F : StationPassiveFactor (Q := Q) ports)
    (U : Unitary (StationPassiveNumber (StationPassivePorts A Q))
      (StationPassiveNumber (StationPassivePorts A Q)))
    (a b : A.Ports → ℕ) (y z : A.Keys → Bool) (u v : ports.rem.E) :
    ⟪ports.V (a,y) u, stationPassiveLift F U (ports.V (b,z) v)⟫_ℂ =
      ⟪stationPassiveBasis (stationPassiveRestrict A Q a),
        U (stationPassiveBasis (stationPassiveRestrict A Q b))⟫_ℂ *
      ((if stationPassiveOther A Q a y = stationPassiveOther A Q b z then 1 else 0) * ⟪u,v⟫_ℂ) := by
  change ⟪ports.V (a,y) u, unitaryOp (stationPassiveLift F U) (ports.V (b,z) v)⟫_ℂ = _
  rw [stationPassiveLift_op F U, ← stationPassive_column F a y u, ← stationPassive_column F b z v,
    F.split.first, F.split.inner, F.restSplit.inner,
    stationBasis_inner (stationCountBasis (StationPassiveRest A Q))]
  by_cases h : stationPassiveOther A Q a y = stationPassiveOther A Q b z
  · rw [ite_eq_left h, ite_eq_left h]
    rfl
  · rw [ite_eq_right h, ite_eq_right h]
    rfl

theorem stationPassiveLift_flag (F : StationPassiveFactor (Q := Q) ports)
    (U : Unitary (StationPassiveNumber (StationPassivePorts A Q))
      (StationPassiveNumber (StationPassivePorts A Q))) (j : A.Keys) (X : Op B)
    (hX : Flag A ports j X) :
    Commute X (unitaryOp (stationPassiveLift F U)) := by
  let C := stationSplitColumns F.restSplit (stationCountBasis (StationPassiveRest A Q))
  let P := stationColumnProjection C {q | q.2 j = true}
  have hP : X = F.split.right.pull P := by
    apply onTotal (stationColumns_total ports)
    rintro ⟨⟨a,y⟩,u⟩
    change X (ports.V (a,y) u) = F.split.right.pull P (ports.V (a,y) u)
    rw [hX, ← stationPassive_column F a y u, F.split.second]
    have hp := stationColumnProjection_apply C {q | q.2 j = true} (stationPassiveOther A Q a y) u
    by_cases hy : y j = true
    · rw [ite_eq_left (show stationPassiveOther A Q a y ∈ {q | q.2 j = true} from hy)] at hp
      rw [ite_eq_left hy]
      exact congrArg (F.split.pair (stationPassiveBasis (stationPassiveRestrict A Q a))) hp.symm
    · rw [ite_eq_right (show stationPassiveOther A Q a y ∉ {q | q.2 j = true} from hy)] at hp
      rw [ite_eq_right hy]
      change 0 = F.split.pair (stationPassiveBasis (stationPassiveRestrict A Q a))
        (P (F.restSplit.pair (stationCountBasis _ (stationPassiveOther A Q a y)) u))
      rw [show P (F.restSplit.pair (stationCountBasis _ (stationPassiveOther A Q a y)) u) = 0 from hp]
      exact (map_zero (pairWith (swapLegs F.split) (stationPassiveBasis (stationPassiveRestrict A Q a)))).symm
  rw [hP, stationPassiveLift_op]
  exact (split_commute F.split _ _).symm

end QG.Scalar.Measurements.Stations
