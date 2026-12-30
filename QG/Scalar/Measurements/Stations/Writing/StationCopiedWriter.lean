import QG.Scalar.Measurements.Stations.Writing.StationCopyList
import QG.Scalar.Measurements.Stations.Writing.StationCopyWork

/-! Simultaneous endpoint comparison through the bounded central cuts. -/

noncomputable section

open QG.ScalarModel QG.Witness QG.Recognition QG.Boson
open scoped Classical

namespace QG.Scalar.Measurements.Stations

open QG.Scalar.Evaporation.TerminalPhaseGraph (originalSectors)
open private stationLeft_mul from QG.Scalar.Measurements.Stations.Writing.StationQuadratureReturn

set_option autoImplicit false
set_option maxHeartbeats 1600000

variable {c : Constants} {x : Realized c} {K Y : Hilbert} {α : Type}

/-- Reversing the order of replacement only requires mixed commutation.
The two tests at a given index need not commute with one another. -/
private theorem stationProduct_replace (l : List α) (hl : l.Nodup)
    (A B : α → Op Y) (q : α → ℂ) (v : Y.E) {δ : ℝ}
    (ha : ∀ i, ‖A i‖ ≤ 1) (hb : ∀ i, ‖B i‖ ≤ 1)
    (hc : ∀ i j, i ≠ j → Commute (A i) (B j))
    (hq : ∀ i, ‖q i‖ = 1) (h : ∀ i, ‖A i v - q i • B i v‖ ≤ δ) :
    ‖(l.map q).prod‖ = 1 ∧ ‖(l.reverse.map B).prod‖ ≤ 1 ∧
    ‖(l.map A).prod v - (l.map q).prod • (l.reverse.map B).prod v‖ ≤ l.length * δ := by
  induction l with
  | nil =>
    have hOne : ‖(1 : Op Y)‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => (one_mul ‖u‖).symm.le
    simpa using hOne
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp hl
    obtain ⟨hq',hb',he⟩ := ih hl
    let Q := (l.map q).prod
    let T := (l.reverse.map B).prod
    let u := (l.map A).prod v
    have hSwap : Commute (A i) T := by
      apply Commute.list_prod_right
      intro C hC
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hC
      exact hc i j (fun h => hi (h.symm ▸ List.mem_reverse.mp hj))
    have hFirst : ‖A i u - A i (Q • T v)‖ ≤ (l.length:ℝ)*δ := by
      rw [← map_sub]
      exact ((A i).le_opNorm _).trans ((mul_le_of_le_one_left
        (norm_nonneg _) (ha i)).trans he)
    have hSecond : ‖A i (Q • T v) - (q i*Q) • T (B i v)‖ ≤ δ := by
      have hSwap' : A i (T v) = T (A i v) := DFunLike.congr_fun hSwap.eq v
      rw [map_smul,hSwap',mul_comm (q i),mul_smul,← smul_sub,← map_smul,← map_sub,
        norm_smul,show ‖Q‖ = 1 from hq',one_mul]
      exact (T.le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _) hb').trans (h i))
    simp only [List.map_cons,List.prod_cons,List.reverse_cons,List.map_append,
      List.prod_append,List.map_nil,List.prod_nil,mul_one,List.length_cons,Nat.cast_add,Nat.cast_one]
    refine ⟨by rw [norm_mul,hq i,hq',one_mul],(norm_mul_le _ _).trans ?_,?_⟩
    · exact (mul_le_of_le_one_right (norm_nonneg _) (hb i)).trans hb'
    · rw [add_mul,one_mul]
      exact (norm_sub_le_norm_sub_add_norm_sub _ (A i (Q • T v)) _).trans
        (add_le_add hFirst hSecond)

private theorem stationInstall_norm (P : StationCopy x) (R : Split x.H K Y)
    (A B : Op Y) (q : ℂ) (z : K.E) :
    let v := R.pair x.o z
    let J := P.install R
    ‖J.left.pull A v - q • J.left.pull B v‖ = ‖A v - q • B v‖ := by
  intro v J
  have hInit : J.pair v P.z = v := P.initial R z
  have hAct (D : Op Y) : J.left.pull D v = J.pair (D v) P.z :=
    (congrArg (J.left.pull D) hInit.symm).trans (J.first _ _ _)
  rw [hAct,hAct]
  change ‖pairWith J P.z (A v) - q • pairWith J P.z (B v)‖ = _
  rw [← map_smul,← map_sub]
  change ‖J.pair _ P.z‖ = _
  rw [pairNorm,P.unit,mul_one]

private theorem stationInstall_product (J : Split Y K Y) (A : α → Op Y) (l : List α) :
    (l.map (fun i => J.left.pull (A i))).prod = J.left.pull (l.map A).prod := by
  induction l with
  | nil => exact J.left.total.symm
  | cons i l ih => rw [List.map_cons,List.map_cons,List.prod_cons,List.prod_cons,ih,stationLeft_mul]

/-- Compare the full evolution and the sharp list on a single vacuum
column. Only the cuts have to pay the Weyl cost of a matrix insertion. -/
theorem stationCopiedWriter (R : Split x.H K Y) (P : StationCopy x) (C : α → StationCopy x)
    (l : List α) (hl : l.Nodup) (U : Unitary Y Y) (V F : α → Unitary Y Y)
    (B : α → Op Y) (q : α → ℂ) (z : K.E) (hz : ‖z‖ ≤ 1)
    {D η δ r κ : ℝ} (hD : 0 ≤ D) (hη : 0 ≤ η)
    (hB : ∀ i, ‖B i‖ ≤ 1) (hCost : ∀ i, StationWeylCost (originalSectors x) R (B i) D)
    (hCut : ∀ i, StationColumnChange x R ((P.install R).left.pull (B i))
      (((C i).install R).left.pull (B i)) η)
    (hSharp : ∀ i j, i ≠ j → Commute (unitaryOp (F i)) (B j))
    (hMixed : ∀ i j, i ≠ j → Commute (((C i).install R).left.pull (unitaryOp (V i)))
      (((C j).install R).left.pull (B j)))
    (hFull : StationColumnChange x R ((P.install R).left.pull (unitaryOp U))
      (l.map (fun i => ((C i).install R).left.pull (unitaryOp (V i)))).prod δ)
    (hq : ∀ i, ‖q i‖ = 1) :
    let v := R.pair x.o z
    (∀ i, ‖V i v - q i • F i v‖ ≤ r) →
    (∀ i, ‖B i v - F i v‖ ≤ κ) →
    let n : ℝ := l.length
    let Q := (l.map q).prod
    ‖Q‖ = 1 ∧ ‖U v - Q • (l.map (fun i => unitaryOp (F i))).prod v‖ ≤
      δ + n*(r+2*κ) + n*η*(1+n*D) := by
  intro v hV hF n Q
  let J := P.install R
  let S := fun i => unitaryOp (F i)
  let A := fun i => ((C i).install R).left.pull (unitaryOp (V i))
  let E := fun i => ((C i).install R).left.pull (B i)
  let T := fun i => J.left.pull (B i)
  have hBound (C : StationCopy x) (i : α) : ‖(C.install R).left.pull (B i)‖ ≤ 1 :=
    (pullNorm (C.install R).left.toOperation _).trans (hB i)
  have hStep (i : α) : ‖A i v - q i • E i v‖ ≤ r + κ := by
    rw [stationInstall_norm (C i) R (unitaryOp (V i)) (B i) (q i) z]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (q i • F i v) _).trans (add_le_add (hV i) ?_)
    rw [← smul_sub,norm_smul,hq i,one_mul,norm_sub_rev]
    exact hF i
  obtain ⟨hQ,_,hProduct⟩ := stationProduct_replace l hl A E q v
    (fun i => (pullNorm ((C i).install R).left.toOperation _).trans (stationUnitaryNorm _))
    (fun i => hBound (C i) i) hMixed hq hStep
  have hCentral : ‖(l.map S).prod v - (l.reverse.map B).prod v‖ ≤ n*κ := by
    have h := stationProduct_replace l hl S B (fun _ => 1) v (fun i => stationUnitaryNorm (F i))
      hB hSharp (fun _ => norm_one) (δ := κ) (fun i => by rw [one_smul,norm_sub_rev]; exact hF i)
    simpa only [List.prod_map_one,one_smul] using h.2.2
  have hChange := (stationCopyList R l.reverse T E hD hη (fun i _ =>
    ⟨hBound P i,hBound (C i) i,P.cost R (hCost i),hCut i⟩)).2.2.2
  rw [List.length_reverse] at hChange
  have hOne : ‖J.left.pull (unitaryOp U) v - (l.map A).prod v‖ ≤ δ := by
    rw [norm_sub_rev]
    exact (hFull.initial z).trans (mul_le_of_le_one_right hFull.1 hz)
  have hTwo : ‖Q • (l.reverse.map E).prod v - Q • (l.reverse.map T).prod v‖ ≤ n*η*(1+n*D) := by
    rw [← smul_sub,norm_smul,show ‖Q‖ = 1 from hQ,one_mul]
    exact (hChange.initial z).trans (mul_le_of_le_one_right hChange.1 hz)
  have hThree : ‖Q • (l.reverse.map T).prod v - Q • J.left.pull (l.map S).prod v‖ ≤ n*κ := by
    rw [← smul_sub,norm_smul,show ‖Q‖ = 1 from hQ,one_mul,stationInstall_product J B]
    have he := stationInstall_norm P R (l.map S).prod (l.reverse.map B).prod 1 z
    simp only [one_smul] at he
    rw [norm_sub_rev]
    exact he.trans_le hCentral
  refine ⟨hQ,?_⟩
  change ‖unitaryOp U v - Q • (l.map S).prod v‖ ≤ _
  rw [← stationInstall_norm P R (unitaryOp U) (l.map S).prod Q z]
  refine (norm_sub_le_norm_sub_add_norm_sub _ ((l.map A).prod v) _).trans ?_
  refine (add_le_add hOne ((norm_sub_le_norm_sub_add_norm_sub _ (Q • (l.reverse.map E).prod v) _).trans
    (add_le_add hProduct ((norm_sub_le_norm_sub_add_norm_sub _ (Q • (l.reverse.map T).prod v) _).trans
      (add_le_add hTwo hThree))))).trans_eq ?_
  dsimp only [n]
  ring

end QG.Scalar.Measurements.Stations
