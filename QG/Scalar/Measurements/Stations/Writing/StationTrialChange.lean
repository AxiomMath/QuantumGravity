import QG.Scalar.Measurements.Stations.Writing.StationCopyInstrument
import QG.Scalar.Measurements.Stations.Writing.StationPilotBranch
import QG.Scalar.Measurements.Stations.Writing.StationCopyList

/-! The reached change through a write, six adaptive observations and a read. -/

noncomputable section

open QG.ScalarModel QG.ScalarModel.Null QG.Boson QG.Recognition QG.Witness
open scoped Classical InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open Canonical.Stations
open ScalarModel.Stations (Record prefixRecord)
open QG.Scalar.Evaporation.TerminalPhaseGraph (originalSectors)

set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {c : Constants} {x : Realized c} {w : Field x} {e : Canonical.Background x}
    {H : Harmonics} {b : ℝ} {χ : Test} {Q : Prior e χ b H} {N : ℕ} {L C : ℝ}
    {K Y : Hilbert} {α : Type}
    {Z : α ⊕ Fin 6 → Submodule ℂ RealFrameAmbient} [∀ i, CompleteSpace (Z i)]

open private stationLeft_mul from QG.Scalar.Measurements.Stations.Writing.StationQuadratureReturn

/-- The ordinary experiment uses a single field, with no resets between arms. -/
def stationOrdinaryTrial (R : Split x.H K Y) (T : PilotPlan w Q N L C)
    (U : ∀ i r, Fin (T.arms i r).P → Unitary x.H x.H) (r : Record)
    (D W : Unitary Y Y) : Op Y :=
  unitaryOp D * ((List.finRange 6).reverse.map
    (fun i => R.left.pull (stationPilotAtoms T U r i))).prod * unitaryOp W

/-- Compare each unitary level before the Fourier readout. -/
def StationCopies.pilotLevels (P : StationCopies x Z) (R : Split x.H K Y)
    (T : PilotPlan w Q N L C) (U : ∀ i r, Fin (T.arms i r).P → Unitary x.H x.H)
    (M δ : ℝ) : Prop :=
  ∀ i r, r ∈ T.records → ∀ j,
    let A := R.left.pull (P.common.J.left.pull (unitaryOp (U i r j)))
    let B := R.left.pull ((P.own (.inr i)).J.left.pull (unitaryOp (U i r j)))
    StationWeylCost (originalSectors x) R A M ∧ StationColumnChange x R A B δ

private theorem stationCopyDataNorm (P : StationCopies x Z) (R : Split x.H K Y)
    (l : List α) (D : α → Unitary Y Y) :
    ‖(l.map (fun i => ((P.own (.inl i)).install R).left.pull (unitaryOp (D i)))).prod‖ ≤ 1 := by
  induction l with
  | nil => exact ContinuousLinearMap.norm_id_le
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons]
    apply (norm_mul_le _ _).trans
    exact (mul_le_of_le_one_right (norm_nonneg _) ih).trans
      ((pullNorm _ _).trans (stationUnitaryNorm _))

theorem StationCopies.trialChange (P : StationCopies x Z) (R : Split x.H K Y)
    (T : PilotPlan w Q N L C) (U : ∀ i r, Fin (T.arms i r).P → Unitary x.H x.H)
    (he : ∀ i r, T.authorized i r) (r : ↥T.records) (l : List α)
    (D W : Unitary Y Y) (d w₀ : α → Unitary Y Y) {M δ : ℝ}
    (hp : P.pilotLevels R T U M δ)
    (hcD : StationWeylCost (originalSectors x) R (unitaryOp D) M)
    (hcW : StationWeylCost (originalSectors x) R (unitaryOp W) M)
    (hd : StationColumnChange x R ((P.common.install R).left.pull (unitaryOp D))
      (l.map (fun i => ((P.own (.inl i)).install R).left.pull (unitaryOp (d i)))).prod δ)
    (hw : StationColumnChange x R ((P.common.install R).left.pull (unitaryOp W))
      (l.map (fun i => ((P.own (.inl i)).install R).left.pull (unitaryOp (w₀ i)))).prod δ) :
    StationColumnChange x R
      ((P.common.install R).left.pull (stationOrdinaryTrial R T U r.val D W))
      (P.trialWord R l (List.finRange 6).reverse (fun i => unitaryOp (d i))
        (fun i => unitaryOp (w₀ i)) (stationPilotAtoms T U r.val)) (8*δ*(1+8*M)) := by
  let m := (List.finRange 6).reverse
  let A := stationPilotAtoms T U r.val
  let J₀ := P.common.install R
  let B (V : Unitary Y Y) (F : α → Unitary Y Y) : Op Y × Op Y :=
    (J₀.left.pull (unitaryOp V),
     (l.map (fun i => ((P.own (.inl i)).install R).left.pull (unitaryOp (F i)))).prod)
  let F (i : Fin 6) : Op Y × Op Y :=
    (J₀.left.pull (R.left.pull (A i)), R.left.pull ((P.own (.inr i)).J.left.pull (A i)))
  let words := B D d :: (m.map F ++ [B W w₀])
  let valid (p : Op Y × Op Y) := ‖p.1‖ ≤ 1 ∧ ‖p.2‖ ≤ 1 ∧
    StationWeylCost (originalSectors x) R p.1 M ∧ StationColumnChange x R p.1 p.2 δ
  have hV (V : Unitary Y Y) (G : α → Unitary Y Y)
      (hc : StationWeylCost (originalSectors x) R (unitaryOp V) M)
      (hg : StationColumnChange x R (B V G).1 (B V G).2 δ) : valid (B V G) :=
    ⟨(pullNorm J₀.left.toOperation _).trans (stationUnitaryNorm _),
      stationCopyDataNorm P R l G, P.common.cost R hc, hg⟩
  have hF (i : Fin 6) : valid (F i) := by
    have hri := (T.all r.val).mp r.property i
    have ha : T.permit i r.val = true ∧ ∀ j < i, T.permit j r.val = true := he i r.val
    rw [ite_eq_left ha, T.adaptive i r.val] at hri
    dsimp only [valid,F,J₀]
    rw [P.common.field]
    exact stationPilotBranch _ (U i (prefixRecord r.val i)) ⟨_,hri⟩ R P.common
      (P.own (.inr i)) (hp i _ (T.paddedRecord r.val r.property i))
  have hall : ∀ p ∈ words, valid p := by
    intro p h
    simp only [words,List.mem_cons,List.mem_append,List.mem_map,List.not_mem_nil,
      or_false] at h
    rcases h with rfl | ⟨i,_,rfl⟩ | rfl
    · exact hV D d hcD hd
    · exact hF i
    · exact hV W w₀ hcW hw
  have hchange := (stationCopyList R words Prod.fst Prod.snd hcD.1 hd.1 hall).2.2.2
  have hprod : (m.map (fun i => J₀.left.pull (R.left.pull (A i)))).prod =
      J₀.left.pull (m.map (fun i => R.left.pull (A i))).prod := by
    generalize m = s
    induction s with
    | nil => exact J₀.left.total.symm
    | cons a s ih => rw [List.map_cons,List.map_cons,List.prod_cons,List.prod_cons,ih,stationLeft_mul]
  have hlen : (words.length:ℝ) = 8 := by
    simp only [words,m,List.length_cons,List.length_append,List.length_map,List.length_reverse,
      List.length_finRange,List.length_nil]
    norm_num
  rw [hlen] at hchange
  simp only [words, List.map_cons, List.map_append, List.map_map, List.map_nil, List.prod_cons,
    List.prod_append, List.prod_nil, mul_one, B, F, Function.comp_def, hprod,
    ← mul_assoc, stationLeft_mul] at hchange
  exact hchange

end QG.Scalar.Measurements.Stations
