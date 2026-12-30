import QG.Scalar.Measurements.Stations.Readout.StationMarkMove
import QG.Scalar.Measurements.Stations.Recovery.StationInnerStock
import QG.Scalar.Measurements.Stations.Recovery.StationSurvivorMark

/-! Direct logical entries on any marked number frame with the aligned moves. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open scoped Classical BigOperators InnerProductSpace
open QG.ScalarModel QG.ScalarModel.Shares QG.ScalarModel.Null QG.Recognition QG.Witness QG.Boson
open QG.Canonical QG.Canonical.Stations QG.Canonical.StationFlags
open QG.Scalar.Records (op_ext_ket swapLegs)
open private stationColumns_total from QG.Scalar.Measurements.Stations.QuantumFields.StationExchangeColumns
open private stationLeft_mul from QG.Scalar.Measurements.Stations.Writing.StationQuadratureReturn
open private stationLevel_pos survivorLetter from QG.Scalar.Measurements.Stations.Recovery.StationSurvivorNumber
open private logicalLetters logicalSurvivorLetter from QG.Scalar.Measurements.Stations.Readout.StationSharpLogical
open private innerInput_number from QG.Scalar.Measurements.Stations.Recovery.StationInnerStock

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 5000000

private theorem stationMarkBlock {N : ℕ} {k : Scale N} {Q : Mask} {H : Hilbert}
    (Z : Columns H (k.Ports → ℕ)) (F : StationColumnFactor Z (survivorMarkIndex k Q))
    (p q : SurvivorPorts k Q → ℕ) :
    stationNumberBlock (fun i : SurvivorPorts k Q => stationMarkMove Z i.val) p q =
      F.split.left.pull (outer (stationCountBasis _ q) (stationCountBasis _ p)) := by
  apply onTotal (stationColumns_total Z)
  rintro ⟨r,v⟩
  let e : SurvivorPorts k Q ↪ k.Ports := ⟨Subtype.val,Subtype.val_injective⟩
  let R := stationNumberRestrict e
  let M := survivorMarkIndex k Q
  let target := R.symm (q,(R r).2)
  have hDest : M target = (q,(M r).2) := by
    have h := R.apply_symm_apply (q,(R r).2)
    refine Prod.ext ?_ ?_
    · change (R target).1 = q
      exact congrArg Prod.fst h
    · funext i
      have hi : i.val ∉ Set.range e := by
        rintro ⟨j,hj⟩
        exact i.property (show i.val.2.2 ∈ Q from hj ▸ j.property)
      change target i.val = r i.val
      exact congrFun (congrArg Prod.snd h) ⟨i.val,hi⟩
  have hApply := stationNumberBlock_apply (fun i => stationMarkMove Z (e i)) e (fun a => Z.V a v)
    (fun i n m a => stationMarkMove_apply Z (e i) n m a v) p q r
  change stationNumberBlock (fun i => stationMarkMove Z (e i)) p q (Z.V r v) =
    F.split.left.pull (outer (stationCountBasis _ q) (stationCountBasis _ p)) (Z.V r v)
  rw [hApply]
  conv_rhs =>
    rw [← F.column r v, F.split.first, outer, InnerProductSpace.rankOne_apply, stationBasis_inner]
  by_cases hp : (R r).1 = p
  · have hp' : p = (M r).1 := hp.symm
    rw [ite_eq_left hp, ite_eq_left hp', one_smul, ← F.column target v]
    change F.split.pair (stationCountBasis _ (M target).1)
      (F.restSplit.pair (stationCountBasis _ (M target).2) v) = _
    rw [hDest]
  · have hp' : p ≠ (M r).1 := Ne.symm hp
    rw [ite_eq_right hp, ite_eq_right hp', zero_smul]
    exact ((pairWith F.split _).map_zero).symm

variable {c : Constants} {x : Realized c} {w : Field x}
    {e : Canonical.Background x} {b : ℝ} {χ : Test} {H : Harmonics}
    {P : Prior e χ b H} {S : History → Tangent} {N : ℕ} {k : Scale N}
    {C₅ : Encoder} {L C : ℝ} {A : Slots P k} {E : Code k C₅}
    {T : PilotPlan w P N L C}

namespace StationSharpRows

variable {D : Reader w S A T} {W : ∀ θ, Writer w S P A E θ L C}
    {β : P.box} {Y : Hilbert} (B : StationSharpRows D W β Y)

private theorem markNumberEntry {Q : Mask}
    (Z : Columns x.H (k.Ports → ℕ)) (F : StationColumnFactor Z (survivorMarkIndex k Q))
    (V : Unitary Y Y)
    (hMove : ∀ i : k.Ports, i.2.2 ∈ Q → ∀ n m p y,
      B.R.left.pull (stationMarkMove Z i n m) (V (B.number p y)) =
        if p i = n then V (B.number (changeNumber p i m) y) else 0)
    (X : Op (SurvivorNumber k Q)) (p q : k.Ports → ℕ) (y z : B.idle.E) :
    let e : SurvivorPorts k Q ↪ k.Ports := ⟨Subtype.val,Subtype.val_injective⟩
    ⟪V (B.number p y), B.R.left.pull (F.split.left.pull X) (V (B.number q z))⟫_ℂ =
      if (stationNumberRestrict e p).2 = (stationNumberRestrict e q).2 then
        ⟪stationCountBasis _ (stationNumberRestrict e p).1,
          X (stationCountBasis _ (stationNumberRestrict e q).1)⟫_ℂ * ⟪y,z⟫_ℂ else 0 := by
  intro e
  let receive (X : Op (SurvivorNumber k Q)) := B.R.left.pull (F.split.left.pull X)
  let move (i : SurvivorPorts k Q) := stationMarkMove Z i.val
  have hMul (X Y : Op (SurvivorNumber k Q)) : receive (X * Y) = receive X * receive Y := by
    simp only [receive, ← stationLeft_mul]
  have hScale (a : ℂ) (X : Op (SurvivorNumber k Q)) : receive (a • X) = a • receive X := by
    simp only [receive, map_smul]
  have hSelf (n : SurvivorPorts k Q → ℕ) (a b : Y.E) :
      let P := outer (stationCountBasis _ n) (stationCountBasis _ n)
      ⟪receive P a,b⟫_ℂ = ⟪a,receive P b⟫_ℂ := by
    intro P
    rw [← ContinuousLinearMap.adjoint_inner_right]
    have hAdj : (receive P).adjoint = receive P := by
      dsimp only [receive]
      rw [← pullAdjoint B.R.left.toOperation, ← pullAdjoint F.split.left.toOperation]
      simp only [P, outer, InnerProductSpace.adjoint_rankOne]
    rw [hAdj]
  have hUnit (a b : SurvivorPorts k Q → ℕ) (r : k.Ports → ℕ) (u : B.idle.E)
      (hr : (stationNumberRestrict e r).1 = a) :
      receive (outer (stationCountBasis _ b) (stationCountBasis _ a)) (V (B.number r u)) =
        V (B.number ((stationNumberRestrict e).symm (b,(stationNumberRestrict e r).2)) u) := by
    have hBlock := stationNumberBlock_apply (fun i n m => B.R.left.pull (move i n m)) e
      (fun n => V (B.number n u)) (fun i n m r => hMove i.val i.property n m r u) a b r
    rw [ite_eq_left hr, stationNumberBlock_map move a b B.R.left.pull B.R.left.total
      (fun X Y => (stationLeft_mul B.R X Y).symm), stationMarkBlock Z F a b] at hBlock
    exact hBlock
  have hFix (a : SurvivorPorts k Q → ℕ) (r : k.Ports → ℕ)
      (hr : (stationNumberRestrict e r).1 = a) :
      receive (outer (stationCountBasis _ a) (stationCountBasis _ a)) (V (B.number r y)) =
        V (B.number r y) := by
    have hBack : (stationNumberRestrict e).symm (a,(stationNumberRestrict e r).2) = r := by
      rw [← hr, Prod.eta, Equiv.symm_apply_apply]
    exact (hUnit a a r y hr).trans (congrArg (fun n => V (B.number n y)) hBack)
  have hInner (m n : k.Ports → ℕ) :
      ⟪V (B.number m y),V (B.number n z)⟫_ℂ =
        @ite ℂ (m = n) (Classical.propDecidable _) ⟪y,z⟫_ℂ 0 := by
    have h := (V.inner_map_map _ _).trans (B.number_inner m n y z)
    by_cases hmn : m = n
    · simpa only [ite_eq_left hmn] using h
    · simpa only [ite_eq_right hmn] using h
  have hEntry := stationNumberBlock_entry e (fun n => V (B.number n y)) (fun n => V (B.number n z))
    ⟪y,z⟫_ℂ hInner receive hMul hScale hSelf hFix (fun a b r hr => hUnit a b r z hr) X p q
  by_cases hpq : (stationNumberRestrict e p).2 = (stationNumberRestrict e q).2
  · simpa only [ite_eq_left hpq] using hEntry
  · simpa only [ite_eq_right hpq] using hEntry

/-- The marked survivor decoder preserves logical matrix entries and the idle inner product. -/
theorem markEntry {Q : Mask} (hQ : Q.card = 3)
    (Z : Columns x.H (k.Ports → ℕ)) (F : StationColumnFactor Z (survivorMarkIndex k Q))
    (R : StationBandRead C₅ k Q) (V : Unitary Y Y)
    (hMove : ∀ i : k.Ports, i.2.2 ∈ Q → ∀ n m p y,
      B.R.left.pull (stationMarkMove Z i n m) (V (B.number p y)) =
        if p i = n then V (B.number (changeNumber p i m) y) else 0)
    (X : Op (StationRows.Logical k)) (u v : (StationRows.Logical k).E) (y z : B.idle.E) :
    ⟪V (B.R.pair x.o (B.innerInput y u)),B.R.left.pull (F.split.left.pull (R.split.left.pull X))
      (V (B.R.pair x.o (B.innerInput z v)))⟫_ℂ = ⟪u,X v⟫_ℂ * ⟪y,z⟫_ℂ := by
  let O := R.split.left.pull X
  let receive := B.R.left.pull (F.split.left.pull O)
  let enter (η : B.idle.E) : Between (StationRows.Logical k) Y :=
    V.toLinearIsometry.toContinuousLinearMap.comp ((pairWith (swapLegs B.R) x.o).comp (B.innerInput η))
  let push (η : B.idle.E) (n : k.Ports → ℕ) := V (B.number n η)
  let word (η : B.idle.E) (b : k.Codewords) :=
    ∑ r : StationLetterIndex k.Ports, stationLetterWeight k.level b r • push η (stationLetterNumber k.level r)
  let e₀ : SurvivorPorts k Q ↪ k.Ports := ⟨Subtype.val, Subtype.val_injective⟩
  have hKet (i j : k.Places → Shares.String k.s) :
      ⟪enter y (ket i), receive (enter z (ket j))⟫_ℂ = ⟪ket i,X (ket j)⟫_ℂ * ⟪y,z⟫_ℂ := by
    change ⟪V (B.R.pair x.o (B.innerInput y (ket i))),
      receive (V (B.R.pair x.o (B.innerInput z (ket j))))⟫_ℂ = _
    rw [innerInput_number B, innerInput_number B]
    refine stationInnerLogical Q hQ X O (R.entry X) (word y) (word z) receive ⟪y,z⟫_ℂ ?_ i j
    intro b b'
    have hWord (η : B.idle.E) (b : k.Codewords) : word η b = logicalLetters k.level (push η) b := by
      unfold word logicalLetters
      refine Finset.sum_congr
        (congrArg (@Finset.univ (StationLetterIndex k.Ports)) (Subsingleton.elim _ _)) fun r _ => ?_
      exact congrArg
        (fun I : Fintype k.Ports =>
          @stationLetterWeight k.Ports I k.level b r • push η (stationLetterNumber k.level r))
        (Subsingleton.elim _ _)
    rw [hWord, hWord]
    have hNum := stationLetterRestrict e₀ (stationLevel_pos k) (push y) (push z) receive O ⟪y,z⟫_ℂ (by
      intro p q
      have he := markNumberEntry B Z F V hMove O p q y z
      change ⟪push y p, receive (push z q)⟫_ℂ =
        (if (stationNumberRestrict e₀ p).2 = (stationNumberRestrict e₀ q).2 then
          ⟪stationCountBasis _ (stationNumberRestrict e₀ p).1,
            O (stationCountBasis _ (stationNumberRestrict e₀ q).1)⟫_ℂ * ⟪y,z⟫_ℂ else 0) at he
      by_cases hpq : (stationNumberRestrict e₀ p).2 = (stationNumberRestrict e₀ q).2
      · simpa only [ite_eq_left hpq] using he
      · simpa only [ite_eq_right hpq] using he) b b'
    refine hNum.trans ?_
    by_cases he : ∀ t : k.Ports, t ∉ Set.range e₀ → b t = b' t
    · have he' : ∀ t : k.Ports, t ∉ Set.range (fun p : SurvivorPorts k Q => p.val) → b t = b' t := he
      rw [ite_eq_left he, ite_eq_left he']
      apply congrArg (fun c : ℂ => c * ⟪y,z⟫_ℂ)
      refine congrArg₂ (fun a b : (SurvivorNumber k Q).E => ⟪a,O b⟫_ℂ) ?_ ?_
      · exact logicalSurvivorLetter _ _ k.level (b ∘ e₀)
      · exact logicalSurvivorLetter _ _ k.level (b' ∘ e₀)
    · have he' : ¬∀ t : k.Ports, t ∉ Set.range (fun p : SurvivorPorts k Q => p.val) → b t = b' t := he
      rw [ite_eq_right he, ite_eq_right he']
  let test : Op (StationRows.Logical k) := (enter y).adjoint.comp (receive.comp (enter z))
  have hTest : test = ⟪y,z⟫_ℂ • X := by
    apply op_ext_ket (ι := k.Places → Shares.String k.s)
    intro i j
    change ⟪ket i, (enter y).adjoint (receive (enter z (ket j)))⟫_ℂ = _
    rw [ContinuousLinearMap.adjoint_inner_right, hKet, smul_apply, inner_smul_right, mul_comm]
  change ⟪enter y u, receive (enter z v)⟫_ℂ = _
  calc
    _ = ⟪u, test v⟫_ℂ := (ContinuousLinearMap.adjoint_inner_right (enter y) u _).symm
    _ = _ := by rw [hTest, smul_apply, inner_smul_right, mul_comm]

end StationSharpRows

end QG.Scalar.Measurements.Stations
