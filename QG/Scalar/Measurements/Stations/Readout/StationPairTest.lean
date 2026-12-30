import QG.Scalar.Measurements.Stations.Readout.StationPairMatrix
import QG.Scalar.Measurements.Stations.Recovery.StationBandDecoder
import QG.Scalar.Measurements.Stations.Writing.StationNumberLocal
import QG.Scalar.Measurements.Stations.Readout.StationPassiveBand

/-! A calibrated logical test commutes with every full number-and-flag test on a disjoint mask. -/

noncomputable section
open scoped Classical InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Shares QG.Recognition QG.Witness QG.Scalar.Records
open QG.ScalarModel.Null QG.Canonical.Null QG.Canonical.StationRows QG.Canonical.Stations
open private stationLeft_commute_of_basis from QG.Scalar.Measurements.Stations.Writing.StationNumberLocal
open private stationPull_commute stationPull_symm
  from QG.Scalar.Measurements.Stations.Writing.StationQuadratureReturn

set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {N : ℕ} {k : Scale N}
variable {c : Constants} {x : Realized c} {w : Field x} {S : History → Tangent}
  {e : QG.Canonical.Background x} {χ : Test} {b C L : ℝ} {ℋ : Harmonics}
  {P : Prior e χ b ℋ} {U : Slots P k} {T : PilotPlan w P N L C}

theorem stationPairTest (D : Reader w S U T) (Q R : Mask) (h : Disjoint Q R)
    (F : StationColumnFactor D.ports (stationPairIndex U.layout Q))
    (Z : Op (StationCountRegister (Fin k.s → StationPairLabel U.layout Q)))
    {C₅ : Encoder} {E : Code k C₅} {M : Mask} {d : ReadDecoder D E M R}
    (B : StationBandDecoder d) (X : Op (Logical k)) :
    Commute (F.split.left.pull Z) (B.test X) := by
  refine stationPairCommute D Q R h F Z (B.test X) ?_
  intro Y hY
  let port := survivorWrittenPort U.layout R
  let V := d.undo
  have hMul (A B : Op D.lab.equipment) : pullOp V (A * B) = pullOp V A * pullOp V B := by
    apply ContinuousLinearMap.ext
    intro v
    change V.symm (A (B (V v))) = V.symm (A (V (V.symm (B (V v)))))
    rw [V.apply_symm_apply]
  have hMove (i : SurvivorPorts k R) (n m : ℕ) :
      Commute Y (pullOp V (stationNumberMove D.ports (port i) n m)) := by
    apply stationPassiveSupport D.ports V d.passive (port i) Y
    intro j hj
    have hi : (port i).2.2 ∈ R := i.property
    have hCell : (port i).1.2 = j.1.2 ∧ (port i).2 = j.2 := by
      by_contra hn
      exact hj (by simp only [Layout.unmixCoeff, ite_eq_left hi, ite_eq_right hn])
    apply hY j
    change j.2.2 ∈ R
    rw [← congrArg Prod.snd hCell.2]
    exact hi
  let p : SurvivorPorts k R → ℕ := fun _ => 0
  let J := B.factor.equipment.split
  let basis := stationCountBasis (SurvivorPorts k R → ℕ)
  have hUnits (q : SurvivorPorts k R → ℕ) :
      Commute Y (pullOp V (J.left.pull (outer (basis q) (basis p)))) := by
    have hBlock : stationNumberBlock (fun i => stationNumberMove D.ports (port i)) p q =
        J.left.pull (outer (basis q) (basis p)) :=
      stationReceiverBlock D.ports B.factor.equipment p q
    rw [← hBlock, ← stationNumberBlock_map _ p q (pullOp V) (unitPull V) hMul]
    unfold stationNumberBlock
    apply Commute.list_prod_right
    intro A hA
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hA
    exact hMove i (p i) (q i)
  have hBack (A : Op D.lab.equipment) : pullOp V.symm (pullOp V A) = A := by
    simpa only [LinearIsometryEquiv.symm_symm] using stationPull_symm V.symm A
  have hConjugated (q : SurvivorPorts k R → ℕ) :
      Commute (pullOp V.symm Y) (J.left.pull (outer (basis q) (basis p))) := by
    simpa only [hBack] using stationPull_commute V.symm (hUnits q)
  have hSplit := stationLeft_commute_of_basis J basis p (pullOp V.symm Y) hConjugated
    (B.read.split.left.pull X)
  change Commute Y (pullOp V (J.left.pull (B.read.split.left.pull X)))
  simpa only [stationPull_symm] using stationPull_commute V hSplit

end QG.Scalar.Measurements.Stations
