import QG.Scalar.Measurements.Stations.Readout.StationMarkProduct
import QG.Scalar.Measurements.Stations.Readout.StationMarkMove
import QG.Scalar.Measurements.Stations.Recovery.StationBandMark
import QG.Scalar.Measurements.Stations.Recovery.StationBandPortTest

/-! Factorization of the copied logical channel through the marked number read. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open scoped Classical InnerProductSpace
open QG.ScalarModel QG.ScalarModel.Shares QG.ScalarModel.Null QG.Witness QG.Recognition QG.Boson QG.Spectral
open QG.Canonical QG.Canonical.Stations QG.Canonical.StationFlags QG.Canonical.StationRows
open QG.Scalar.Records (left_of_commute postChannel postChannel_pull split_commute swapLegs)
open private stationColumns_total from QG.Scalar.Measurements.Stations.QuantumFields.StationExchangeColumns
open private stationLeft_commute_of_basis from QG.Scalar.Measurements.Stations.Writing.StationNumberLocal
open private stationPortFactor_entry stationPortInside_entry_mul from
  QG.Scalar.Measurements.Stations.Pulses.StationPortInside
open private markLiftProduct from QG.Scalar.Measurements.Stations.Readout.StationMarkProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 4200000

/-- Products of marked moves realize all matrix units on the selected number leg. -/
private theorem markFactorBlock {ρ γ : Type} [Fintype ρ] [Fintype γ] {H : Hilbert}
    (T : Columns H (γ → ℕ)) (e : ρ ↪ γ)
    (F : StationColumnFactor T (stationNumberRestrict e)) (p q : ρ → ℕ) :
    stationNumberBlock (fun j => stationMarkMove T (e j)) p q =
      F.split.left.pull (outer (stationCountBasis _ q) (stationCountBasis _ p)) := by
  apply onTotal (stationColumns_total T)
  rintro ⟨r,v⟩
  let E := stationNumberRestrict e
  let m := E.symm (q,(E r).2)
  have hm : E m = (q,(E r).2) := E.apply_symm_apply _
  have hApply := stationNumberBlock_apply (fun j => stationMarkMove T (e j))
    e (fun a => T.V a v) (fun j n m a => stationMarkMove_apply T (e j) n m a v) p q r
  change stationNumberBlock (fun j => stationMarkMove T (e j)) p q (T.V r v) =
    F.split.left.pull (outer (stationCountBasis _ q) (stationCountBasis _ p)) (T.V r v)
  rw [hApply]
  conv_rhs =>
    rw [← F.column r v, F.split.first, outer, InnerProductSpace.rankOne_apply, stationBasis_inner]
  by_cases hp : (E r).1 = p
  · rw [ite_eq_left hp, ite_eq_left hp.symm, one_smul, ← F.column m v, hm]
  · rw [ite_eq_right hp, ite_eq_right (Ne.symm hp), zero_smul]
    exact ((pairWith F.split _).map_zero).symm

private def markBandPort {N : ℕ} (k : Scale N) (Q : Mask) (j : Fin k.s) :
    StationBandPorts k Q ↪ k.Ports :=
  (stationBandPort k Q j).trans ⟨Subtype.val, Subtype.val_injective⟩

/-- Identifies the decoder's band operator in the full flag-free marked number space. -/
private theorem markFactorInside {N : ℕ} {k : Scale N} {Q : Mask} {H : Hilbert}
    (T : Columns H (k.Ports → ℕ)) (F : StationColumnFactor T (survivorMarkIndex k Q))
    (j : Fin k.s) (G : StationColumnFactor T (stationNumberRestrict (markBandPort k Q j)))
    (Y : Op (SurvivorNumber k Q)) (X : Op (StationCountRegister (StationBandNumbers k Q)))
    (hY : ∀ a b : SurvivorPorts k Q → ℕ,
      ⟪stationCountBasis _ a, Y (stationCountBasis _ b)⟫_ℂ =
        if (∀ p, p ∉ Set.range (stationBandPort k Q j) → a p = b p) then
          ⟪stationCountBasis _ (a ∘ stationBandPort k Q j),
            X (stationCountBasis _ (b ∘ stationBandPort k Q j))⟫_ℂ else 0) :
    F.split.left.pull Y = G.split.left.pull X := by
  let g := stationBandPort k Q j
  let e := markBandPort k Q j
  apply onTotal (stationColumns_total T)
  rintro ⟨b,v⟩
  apply eqByTotal (stationColumns_total T)
  rintro ⟨a,u⟩
  change ⟪T.V a u, F.split.left.pull Y (T.V b v)⟫_ℂ =
    ⟪T.V a u, G.split.left.pull X (T.V b v)⟫_ℂ
  rw [stationPortFactor_entry T F, stationPortFactor_entry T G, hY]
  have hRest :
      ((survivorMarkIndex k Q a).2 = (survivorMarkIndex k Q b).2 ∧
        (∀ p : SurvivorPorts k Q, p ∉ Set.range g → a p.val = b p.val)) ↔
      (stationNumberRestrict e a).2 = (stationNumberRestrict e b).2 := by
    constructor
    · rintro ⟨hLost,hOther⟩
      funext p
      change a p.val = b p.val
      by_cases hp : p.val.2.2 ∈ Q
      · exact hOther ⟨p.val,hp⟩ (fun ⟨m,hm⟩ => p.property ⟨m,congrArg Subtype.val hm⟩)
      · exact congrFun hLost ⟨p.val,hp⟩
    · intro hr
      refine ⟨funext fun p => ?_, fun p hp => ?_⟩
      · exact congrFun hr ⟨p.val,fun ⟨m,hm⟩ => by
          have he : (g m).val = p.val := hm
          exact p.property (he ▸ (g m).property)⟩
      · exact congrFun hr ⟨p.val,fun ⟨m,hm⟩ => hp ⟨m,Subtype.ext hm⟩⟩
  have hSelected (n : k.Ports → ℕ) :
      (survivorMarkIndex k Q n).1 ∘ stationBandPort k Q j =
        (stationNumberRestrict (markBandPort k Q j) n).1 := rfl
  rw [hSelected a, hSelected b, ← hRest]
  exact stationPortInside_entry_mul _ _ _ _ _ _ _

private theorem markFactorLocal {c : Constants} {x : Realized c}
    {N : ℕ} {k : Scale N} {C₅ : Encoder} {Q : Mask}
    (R : StationBandRead C₅ k Q) (T₀ : Columns x.H (k.Ports → ℕ))
    (F : StationColumnFactor T₀ (survivorMarkIndex k Q))
    (j : Fin k.s) (C : StationCopy x)
    (hCopy : ∀ (i : k.Ports), i.2.1 = j → ∀ n m, ∃ X : Op x.H,
      stationMarkMove T₀ i n m = C.J.left.pull X)
    (a b : StationBandBits k) :
    ∃ X : Op x.H,
      F.split.left.pull (R.split.left.pull (stationLogicalUnit (stationBandBits k) j a b)) =
        C.J.left.pull X := by
  let e := markBandPort k Q j
  obtain ⟨G⟩ := stationColumnFactor_exists T₀ (stationNumberRestrict e)
  obtain ⟨X,hX⟩ := stationBandLogicalMove R.basis R.split R.product j a b
  have hInside := markFactorInside T₀ F j G
    (R.split.left.pull (stationLogicalUnit (stationBandBits k) j a b)) X hX
  rw [hInside]
  refine ⟨sandwich (pairWith C.J C.z) (G.split.left.pull X),
    (left_of_commute C.J C.z C.unit (G.split.left.pull X) fun S => ?_).symm⟩
  apply (stationLeft_commute_of_basis G.split (stationCountBasis _) 0 (C.J.right.pull S) ?_ X).symm
  intro q
  rw [← markFactorBlock T₀ e G 0 q]
  unfold stationNumberBlock
  apply Commute.list_prod_right
  intro D hD
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp hD
  obtain ⟨V,hV⟩ := hCopy (e p) rfl 0 (q p)
  change Commute (C.J.right.pull S) (stationMarkMove T₀ (e p) 0 (q p))
  rw [hV]
  exact (split_commute C.J V S).symm

private theorem markFactorRun {α : Type} {Y : Hilbert} (U : α → Unitary Y Y) (l : List α) :
    unitaryOp (l.foldr (fun j tail => tail.trans (U j)) (LinearIsometryEquiv.refl ℂ Y.E)) =
      (l.map fun j => unitaryOp (U j)).prod := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    change unitaryOp (U j) *
      unitaryOp (l.foldr (fun m tail => tail.trans (U m)) (LinearIsometryEquiv.refl ℂ Y.E)) =
      unitaryOp (U j) * (l.map fun m => unitaryOp (U m)).prod
    rw [ih]

variable {c : Constants} {x : Realized c} {w : Field x}
    {e : Canonical.Background x} {b : ℝ} {χ : Test} {H : Harmonics}
    {P : Prior e χ b H} {S : History → Tangent} {N : ℕ} {k : Scale N}
    {C₅ : Encoder} {L C : ℝ} {A : Slots P k} {E : Code k C₅}
    {T : PilotPlan w P N L C}

namespace StationSharpRows

variable {D : Reader w S A T} {W : ∀ θ, Writer w S P A E θ L C}
    {β : P.box} {Y : Hilbert} (B : StationSharpRows D W β Y)
    (sh : Shear c) (sectors : Sectors x.H) (basis : WhiteBasis)
    (hx : x.θ.boundary = sh.boundary sectors basis)

/-- The marked field read of the copied evolution gives a channel with factorized logical entries. -/
theorem markFactor (y : B.idle.E) (hy : ‖y‖ = 1) {ι : Type}
    {Z : ι → Submodule ℂ RealFrameAmbient} [∀ i, CompleteSpace (Z i)] (P₀ : StationCopies x Z)
    (row : Fin k.s → ι) (hrow : Function.Injective row)
    (U : Fin k.s → ℝ → Unitary Y Y)
    (hU : ∀ j, StationSolution (B.writeDrive sh sectors basis hx j) 0 (U j))
    (t : ℝ) {Q : Mask} (R : StationBandRead C₅ k Q)
    (T₀ : Columns x.H (k.Ports → ℕ)) (F : StationColumnFactor T₀ (survivorMarkIndex k Q))
    (hCopy : ∀ (i : k.Ports) n m, ∃ X : Op x.H,
      stationMarkMove T₀ i n m = (P₀.own (row i.2.1)).J.left.pull X) :
    let order := (Finset.univ : Finset (Fin k.s)).toList
    let run := (order.map fun j => ((P₀.own (row j)).install B.R).left.pull (unitaryOp (U j t))).prod
    let L := StationRows.Logical k
    ∃ Ψ : Channel L L,
      (∀ (X : Op L) (a b : L.E), ⟪a,Ψ.pull X b⟫_ℂ =
        ⟪B.innerInput y a, stationVacuum x B.R (sandwich run
          (B.R.left.pull (F.split.left.pull (R.split.left.pull X)))) (B.innerInput y b)⟫_ℂ) ∧
      let e := stationBandBits k
      let embed := fun j x => e.symm (Function.update (fun _ => (0 : StationBandBits k)) j x)
      ∀ i h a b : k.Places → Shares.String k.s,
        ⟪ket i, Ψ.pull (mu a b) (ket h)⟫_ℂ =
          ∏ j, ⟪ket (embed j (e i j)), Ψ.pull (stationLogicalUnit e j (e a j) (e b j))
            (ket (embed j (e h j)))⟫_ℂ := by
  intro order run L
  let lift (j : Fin k.s) := stationPrefixIdleLift ((P₀.own (row j)).install B.R) (U j t)
  let evolution := order.foldr (fun j tail => tail.trans (lift j)) (LinearIsometryEquiv.refl ℂ Y.E)
  have hRun : unitaryOp evolution = run := by
    simpa only [evolution, lift, stationPrefixIdleLift_op] using markFactorRun lift order
  let vacant := stationStockInsert (swapLegs B.R) x.o (Cutoffs.vacuumNorm x.D)
  let input := evolution.toLinearIsometry.comp (vacant.comp (B.logicalInput y hy))
  let test (X : Op L) := F.split.left.pull (R.split.left.pull X)
  let Ψ := postChannel (inclusionChannel input)
    (postChannel B.R.left (postChannel F.split.left R.split.left))
  have hEntry (X : Op L) (a b : L.E) : ⟪a, Ψ.pull X b⟫_ℂ =
      ⟪B.innerInput y a, stationVacuum x B.R (sandwich run (B.R.left.pull (test X)))
        (B.innerInput y b)⟫_ℂ := by
    simp only [Ψ, postChannel_pull, station_inclusion_pull]
    change ⟪a, sandwich input.toContinuousLinearMap (B.R.left.pull (test X)) b⟫_ℂ = _
    rw [sandwichEntry, stationVacuum, sandwichEntry, ← hRun, sandwichEntry]
    rfl
  refine ⟨Ψ,hEntry,?_⟩
  intro e embed i h a b
  let loc (j : Fin k.s) := stationLogicalUnit e j (e a j) (e b j)
  have hFull : test (mu a b) = (order.map fun j => test (loc j)).prod := by
    rw [← stationLogicalUnits e a b]
    change F.split.left.pull (R.split.left.pull (order.map loc).prod) = _
    rw [markLiftProduct R.split, markLiftProduct F.split]
  have hLocal (j : Fin k.s) : ∃ X : Op x.H,
      test (loc j) = (P₀.own (row j)).J.left.pull X := by
    exact markFactorLocal R T₀ F j (P₀.own (row j))
      (fun p hp n m => by rw [← hp]; exact hCopy p n m) (e a j) (e b j)
  choose X hX using hLocal
  let read (X : Op x.H) := stationVacuum x B.R (sandwich run (B.R.left.pull X))
  calc
    _ = ⟪B.innerInput y (ket i), read (order.map (fun j => test (loc j))).prod
        (B.innerInput y (ket h))⟫_ℂ :=
      (hEntry (mu a b) (ket i) (ket h)).trans (by rw [hFull])
    _ = ∏ j, ⟪B.innerInput y (ket (embed j (e i j))), read (test (loc j))
          (B.innerInput y (ket (embed j (e h j))))⟫_ℂ := by
      simpa only [hX] using B.markProduct sh sectors basis hx y hy P₀ row hrow U hU t X i h
    _ = _ := Finset.prod_congr rfl fun j _ =>
      (hEntry (loc j) (ket (embed j (e i j))) (ket (embed j (e h j)))).symm

end StationSharpRows

end QG.Scalar.Measurements.Stations
