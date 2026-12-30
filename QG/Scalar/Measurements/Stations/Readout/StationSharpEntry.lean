import QG.Scalar.Measurements.Stations.Readout.StationSharpAlignment
import QG.Scalar.Measurements.Stations.Readout.StationNumberBlockEntry

/-! Matrix entries of surviving receiver tests on the aligned physical stock. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open MeasureTheory Set
open scoped Classical InnerProductSpace Matrix Matrix.Norms.L2Operator

open QG.ScalarModel QG.ScalarModel.Shares QG.ScalarModel.Null QG.Recognition QG.Witness QG.Boson
open QG.Canonical QG.Canonical.Stations QG.Canonical.StationFlags
open QG.ScalarModel.Stations (Record groupAt)
open QG.Scalar.Records (swapLegs)

open private stationLeft_mul from QG.Scalar.Measurements.Stations.Writing.StationQuadratureReturn
open private stationOrdinary_pull_adjoint from QG.Scalar.Measurements.Stations.Writing.StationOrdinaryCommand

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 5000000

private theorem sharpEntry_right_mul {H K Y : Hilbert} (J : Split H K Y) (A B : Op K) :
    J.right.pull (A * B) = J.right.pull A * J.right.pull B :=
  (stationLeft_mul (swapLegs J) A B).symm

private theorem sharpEntry_pull_mul {H : Hilbert} (U : Unitary H H) (A B : Op H) :
    pullOp U (A * B) = pullOp U A * pullOp U B := by
  apply ContinuousLinearMap.ext
  intro x
  change U.symm (A (B (U x))) = U.symm (A (U (U.symm (B (U x)))))
  rw [U.apply_symm_apply]

private theorem sharpEntry_pull_smul {H : Hilbert} (U : Unitary H H) (c : ℂ) (A : Op H) :
    pullOp U (c • A) = c • pullOp U A := by
  apply ContinuousLinearMap.ext
  intro x
  change U.symm ((c • A) (U x)) = c • U.symm (A (U x))
  rw [smul_apply, map_smul]

variable {c : Constants} {x : Realized c} {w : Field x}
    {e : Canonical.Background x} {b : ℝ} {χ : Test} {H : Harmonics}
    {P : Prior e χ b H} {S : History → Tangent} {N : ℕ} {k : Scale N}
    {C₅ : Encoder} {L C : ℝ} {A : Slots P k} {E : Code k C₅}
    {T : PilotPlan w P N L C}

local notation "Row" => StationRows.Group k A.layout.rows

namespace StationSharpRows

variable {D : Reader w S A T} {W : ∀ θ, Writer w S P A E θ L C}
    {β : P.box} {Y : Hilbert} (B : StationSharpRows D W β Y)

theorem number_inner (m n : k.Ports → ℕ) (x y : B.idle.E) :
    ⟪B.number m x,B.number n y⟫_ℂ = if m = n then ⟪x,y⟫_ℂ else 0 := by
  have hVacuum {c' : Constants} (a : Realized c') : ⟪a.o,a.o⟫_ℂ = 1 := by
    simp [inner_self_eq_norm_sq_to_K, Cutoffs.vacuumNorm a.D]
  simp only [number, B.R.inner, B.U.inner, B.X.inner]
  rw [hVacuum, stationBasis_inner, stationBasis_inner]
  by_cases h : m = n <;> simp [h]

theorem number_entry (mask : Mask) (r : Record) (hr : r ∈ T.records) (V : Unitary Y Y)
    (hV : B.Transfers mask r hr V) :
    let C₁ := stationEquipmentColumns A.layout.Ports A.layout.Keys Row (StationReaderSlot T.records)
    ∀ (Q : Mask) (U : Unitary B.readLab.equipment B.readLab.equipment),
      StationRows.PassiveUndo A.layout C₁ Q U →
    ∀ (F : StationColumnFactor C₁ (survivorReceiverIndex A.layout Q)),
    (∀ i : k.Ports, i.2.2 ∈ Q → ∀ j, (i.2.1,i.2.2,j) ∈ stationEnabledRows D mask r hr) →
    let e : SurvivorPorts k Q ↪ k.Ports := ⟨Subtype.val,Subtype.val_injective⟩
    ∀ (X : Op (SurvivorNumber k Q)) (p q : k.Ports → ℕ) (x y : B.idle.E),
      ⟪V (B.number p x), B.R.right.pull (B.U.left.pull (B.X.right.pull
        (pullOp U (F.split.left.pull X)))) (V (B.number q y))⟫_ℂ =
      if (stationNumberRestrict e p).2 = (stationNumberRestrict e q).2 then
        ⟪stationCountBasis _ (stationNumberRestrict e p).1,
          X (stationCountBasis _ (stationNumberRestrict e q).1)⟫_ℂ * ⟪x,y⟫_ℂ else 0 := by
  intro C₁ Q U hUndo F hRows e X p q x y
  let receive (O : Op B.readLab.equipment) :=
    B.R.right.pull (B.U.left.pull (B.X.right.pull (pullOp U O)))
  let lift (O : Op (SurvivorNumber k Q)) := receive (F.split.left.pull O)
  let move (i : SurvivorPorts k Q) := stationNumberMove C₁ (survivorWrittenPort A.layout Q i)
  have hOne : receive 1 = 1 := by
    simp only [receive, unitPull, Channel.total]
  have hMul (O P : Op B.readLab.equipment) : receive (O * P) = receive O * receive P := by
    simp only [receive, sharpEntry_pull_mul, sharpEntry_right_mul, ← stationLeft_mul]
  have hLiftMul (A B : Op (SurvivorNumber k Q)) : lift (A * B) = lift A * lift B := by
    simp only [lift, ← stationLeft_mul, hMul]
  have hLiftScale (c : ℂ) (A : Op (SurvivorNumber k Q)) : lift (c • A) = c • lift A := by
    simp only [lift, receive, sharpEntry_pull_smul, map_smul]
  have hSelf (n : SurvivorPorts k Q → ℕ) (a b : Y.E) :
      let P := outer (stationCountBasis (SurvivorPorts k Q → ℕ) n) (stationCountBasis _ n)
      ⟪lift P a,b⟫_ℂ = ⟪a,lift P b⟫_ℂ := by
    intro P
    have hAdj : (lift P).adjoint = lift P := by
      dsimp only [lift, receive]
      rw [← pullAdjoint, ← pullAdjoint, ← pullAdjoint, stationOrdinary_pull_adjoint, ← pullAdjoint]
      simp only [P, outer, InnerProductSpace.adjoint_rankOne]
    calc
      ⟪lift P a,b⟫_ℂ = ⟪a,(lift P).adjoint b⟫_ℂ :=
        (ContinuousLinearMap.adjoint_inner_right (lift P) a b).symm
      _ = _ := by rw [hAdj]
  have hMove (i : SurvivorPorts k Q) (n m : ℕ) (a : k.Ports → ℕ) (z : B.idle.E) :
      receive (move i n m) (V (B.number a z)) =
        if a (e i) = n then V (B.number (changeNumber a (e i) m) z) else 0 :=
    hV Q U hUndo i.val i.property (hRows i.val i.property) n m a z
  have hUnit (a b : SurvivorPorts k Q → ℕ) (n : k.Ports → ℕ) (z : B.idle.E)
      (hn : (stationNumberRestrict e n).1 = a) :
      lift (outer (stationCountBasis _ b) (stationCountBasis _ a)) (V (B.number n z)) =
        V (B.number ((stationNumberRestrict e).symm (b,(stationNumberRestrict e n).2)) z) := by
    have hBlock := stationNumberBlock_apply (fun i n m => receive (move i n m)) e
      (fun n => V (B.number n z)) (fun i n m n₀ => hMove i n m n₀ z) a b n
    rw [ite_eq_left hn, stationNumberBlock_map move a b receive hOne hMul] at hBlock
    change receive (F.split.left.pull (outer (stationCountBasis _ b) (stationCountBasis _ a)))
      (V (B.number n z)) = _
    rw [← stationReceiverBlock C₁ F a b]
    exact hBlock
  have hFix (a : SurvivorPorts k Q → ℕ) (n : k.Ports → ℕ)
      (hn : (stationNumberRestrict e n).1 = a) :
      lift (outer (stationCountBasis _ a) (stationCountBasis _ a)) (V (B.number n x)) =
        V (B.number n x) := by
    have hBack : (stationNumberRestrict e).symm (a,(stationNumberRestrict e n).2) = n := by
      rw [← hn, Prod.eta, Equiv.symm_apply_apply]
    exact (hUnit a a n x hn).trans (congrArg (fun n => V (B.number n x)) hBack)
  have hInner (m n : k.Ports → ℕ) :
      ⟪V (B.number m x),V (B.number n y)⟫_ℂ =
        @ite ℂ (m = n) (Classical.propDecidable _) ⟪x,y⟫_ℂ 0 := by
    have h := (V.inner_map_map _ _).trans (B.number_inner m n x y)
    by_cases hmn : m = n
    · simpa only [ite_eq_left hmn] using h
    · simpa only [ite_eq_right hmn] using h
  have hEntry := stationNumberBlock_entry e (fun n => V (B.number n x)) (fun n => V (B.number n y))
    ⟪x,y⟫_ℂ hInner lift hLiftMul hLiftScale hSelf hFix (fun a b n hn => hUnit a b n y hn) X p q
  by_cases hpq : (stationNumberRestrict e p).2 = (stationNumberRestrict e q).2
  · simpa only [ite_eq_left hpq] using hEntry
  · simpa only [ite_eq_right hpq] using hEntry

end StationSharpRows

end QG.Scalar.Measurements.Stations
