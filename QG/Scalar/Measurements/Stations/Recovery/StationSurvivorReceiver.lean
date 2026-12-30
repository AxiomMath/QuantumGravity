import QG.Scalar.Measurements.Stations.Recovery.StationSurvivorFactor
import QG.Scalar.Measurements.Stations.Recovery.StationSurvivorLift

/-! The chronological occupation decoder in arbitrary aligned receiver
equipment, with its flags, unused occupations, multiplicity and record. -/

noncomputable section
open scoped Classical InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Shares QG.Recognition QG.Witness QG.Scalar.Records
open QG.Canonical.StationRows

set_option autoImplicit false
set_option maxHeartbeats 1600000

variable {N : ℕ} {k : Scale N} {B H : Hilbert} {I : Type} [Fintype I]

def survivorWrittenPort (A : Layout k) (Q : Mask) : SurvivorPorts k Q ↪ A.Ports where
  toFun d := A.writtenPort d.val
  inj' := by
    intro d e h
    apply Subtype.ext
    exact Prod.ext
      (Prod.ext (A.select.injective (congrArg (fun p : A.Ports => p.1.1) h))
        (congrArg (fun p : A.Ports => p.1.2) h))
      (congrArg (fun p : A.Ports => p.2) h)

abbrev SurvivorReceiverRest (A : Layout k) (Q : Mask) :=
  ({j : A.Ports // j ∉ Set.range (survivorWrittenPort A Q)} → ℕ) × (A.Keys → Bool)

def survivorReceiverIndex (A : Layout k) (Q : Mask) :
    RegisterIndex A ≃ (SurvivorPorts k Q → ℕ) × SurvivorReceiverRest A Q :=
  (Equiv.prodCongr (stationNumberRestrict (survivorWrittenPort A Q)) (Equiv.refl _)).trans
    (Equiv.prodAssoc _ _ _)

private theorem receiverOther_eq (A : Layout k) (Q : Mask)
    (a rest : A.Ports → ℕ) (z y : A.Keys → Bool) :
    (survivorReceiverIndex A Q (a,z)).2 = (survivorReceiverIndex A Q (rest,y)).2 ↔
      z = y ∧ (∀ j, (¬∃ i : k.Ports, i.2.2 ∈ Q ∧ A.writtenPort i = j) → a j = rest j) := by
  have hRange (j : A.Ports) : j ∈ Set.range (survivorWrittenPort A Q) ↔
      ∃ i : k.Ports, i.2.2 ∈ Q ∧ A.writtenPort i = j := by
    constructor
    · rintro ⟨⟨i,hi⟩,h⟩
      exact ⟨i,hi,h⟩
    · rintro ⟨i,hi,h⟩
      exact ⟨⟨i,hi⟩,h⟩
  change ((fun j : {j : A.Ports // j ∉ Set.range (survivorWrittenPort A Q)} => a j.val), z) =
      ((fun j : {j : A.Ports // j ∉ Set.range (survivorWrittenPort A Q)} => rest j.val), y) ↔ _
  rw [Prod.ext_iff]
  constructor
  · rintro ⟨hn, hz⟩
    exact ⟨hz, fun j hj => congrFun hn ⟨j, fun h => hj ((hRange j).mp h)⟩⟩
  · rintro ⟨hz, hn⟩
    exact ⟨funext fun j => hn j.val (fun h => j.property ((hRange j.val).mpr h)), hz⟩

structure SurvivorReceiverFactors (A : Layout k) (Q : Mask) (ports : Columns B (RegisterIndex A))
    (record : Split (Register I) B H) where
  equipment : StationColumnFactor ports (survivorReceiverIndex A Q)
  residual : Hilbert
  records : Split equipment.rest (Register I) residual
  input : Split (SurvivorNumber k Q) residual H
  column : ∀ a z u r,
    input.pair (stationCountBasis _ (fun d => a (A.writtenPort d.val)))
      (records.pair (equipment.restSplit.pair (stationCountBasis _ (survivorReceiverIndex A Q (a,z)).2) u)
        (ket r)) = record.pair (ket r) (ports.V (a,z) u)

theorem survivorReceiverFactors_exists (A : Layout k) (Q : Mask)
    (ports : Columns B (RegisterIndex A)) (record : Split (Register I) B H) :
    Nonempty (SurvivorReceiverFactors A Q ports record) := by
  obtain ⟨F⟩ := stationColumnFactor_exists ports (survivorReceiverIndex A Q)
  obtain ⟨R, ⟨S⟩⟩ := hasSplit F.rest (Register I)
  obtain ⟨J, hJ, _, _, _⟩ := reassociateSplit_exists F.split (swapLegs record) S
  refine ⟨⟨F, R, S, J, fun a z u r => ?_⟩⟩
  rw [hJ]
  exact congrArg (record.pair (ket r)) (F.column (a,z) u)

theorem SurvivorReceiverFactors.aligned {A : Layout k} {Q : Mask}
    {ports : Columns B (RegisterIndex A)} {record : Split (Register I) B H}
    (F : SurvivorReceiverFactors A Q ports record) {C : Encoder} (hQ : Q.card = 3)
    {D : SurvivorRead C k Q} (V : SurvivorLift D F.input) :
    QG.Canonical.StationRows.InnerReads A C ports record Q V.channel := by
  intro r y rest v hv _
  let u₀ := F.records.pair
    (F.equipment.restSplit.pair (stationCountBasis _ (survivorReceiverIndex A Q (rest,y)).2) v) (ket r)
  have hket : ‖ket r‖ = 1 := (EuclideanSpace.basisFun I ℂ).orthonormal.1 r
  have hu₀ : ‖u₀‖ = 1 := by
    rw [pairNorm, pairNorm, (stationCountBasis _).orthonormal.1,
      hv, hket, one_mul, one_mul]
  refine ⟨fun i m => F.input.pair (survivorNumberRaw C Q i m) u₀, ?_, ?_⟩
  · intro i m r' a z u
    rw [← F.column a z u r', F.input.inner]
    dsimp only [u₀]
    rw [F.records.inner, F.equipment.restSplit.inner, stationBasis_inner, ket_inner,
      survivorNumberRaw_entry,
      survivorRaw_weighted C Q i m (fun d b => (letterCoeff k.level b (a (A.writtenPort d)) : ℂ))]
    rw [ite_congr (receiverOther_eq A Q a rest z y).eq (fun _ => rfl) (fun _ => rfl)]
    by_cases hr : r' = r
    · rw [ite_eq_left hr, mul_one]
      by_cases hz : z = y ∧ (∀ j, (¬∃ i : k.Ports, i.2.2 ∈ Q ∧ A.writtenPort i = j) → a j = rest j)
      · rw [ite_eq_left hz, ite_eq_left ⟨hr,hz⟩, one_mul]
        exact mul_comm _ _
      · rw [ite_eq_right hz, ite_eq_right (fun h => hz h.2), zero_mul, mul_zero]
    · simp only [hr, false_and, ite_false, mul_zero]
  · intro i i' X
    apply missing_sum_unnormalized Q hQ
    intro m
    have hscale (j : k.Places → Shares.String k.s) :
        (2 : ℂ) ^ (Fintype.card k.Places * k.s) • F.input.pair (survivorNumberRaw C Q j m) u₀ =
          F.input.pair (survivorNumberCol C Q j m) u₀ := by
      rw [survivorNumberCol_scale]
      exact (map_smul (pairWith F.input u₀) _ _).symm
    rw [hscale, hscale, V.normalized_entry u₀ hu₀, ite_eq_left rfl]

theorem survivorReceiverRead_exists (A : Layout k) (C : Encoder) (hC : FiveCode C)
    (Q : Mask) (hQ : Q.card = 3) (ports : Columns B (RegisterIndex A))
    (record : Split (Register I) B H) :
    ∃ (F : SurvivorReceiverFactors A Q ports record) (D : SurvivorRead C k Q)
      (V : SurvivorLift D F.input), QG.Canonical.StationRows.InnerReads A C ports record Q V.channel := by
  obtain ⟨F⟩ := survivorReceiverFactors_exists A Q ports record
  obtain ⟨D⟩ := survivorRead_exists C hC k Q hQ
  obtain ⟨V⟩ := survivorLift_exists D F.input
  exact ⟨F, D, V, F.aligned hQ V⟩

end QG.Scalar.Measurements.Stations
