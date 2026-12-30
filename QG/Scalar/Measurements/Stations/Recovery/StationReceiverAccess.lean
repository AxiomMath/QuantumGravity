import QG.Scalar.Measurements.Stations.Recovery.StationSurvivorReceiver
import QG.Canonical.Stations

/-! Matrix elements of the selected occupation factor in the actual
chronological memory algebra. -/

noncomputable section
open scoped Classical InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Shares QG.Recognition QG.Witness QG.Scalar.Records
open QG.ScalarModel.Null QG.Canonical.Null QG.Canonical.StationRows QG.Canonical.Stations
open private receiverOther_eq from QG.Scalar.Measurements.Stations.Recovery.StationSurvivorReceiver
open private columnTotal from QG.Scalar.BlackHoles.Evaporation.Observations.InstalledArrayFactor

set_option autoImplicit false
set_option maxHeartbeats 1300000

variable {N : ℕ} {k : Scale N} {B H : Hilbert} {I : Type} [Fintype I]

/-- Supply the record factorization together with the selected operator law. -/
theorem survivorReceiverFactors_left_exists (A : Layout k) (Q : Mask)
    (ports : Columns B (RegisterIndex A)) (record : Split (Register I) B H) :
    ∃ F : SurvivorReceiverFactors A Q ports record,
      ∀ X, F.input.left.pull X = record.right.pull (F.equipment.split.left.pull X) := by
  obtain ⟨F⟩ := stationColumnFactor_exists ports (survivorReceiverIndex A Q)
  obtain ⟨R, ⟨S⟩⟩ := hasSplit F.rest (Register I)
  obtain ⟨J, hJ, hX, _, _⟩ := reassociateSplit_exists F.split (swapLegs record) S
  refine ⟨⟨F, R, S, J, fun a z u r => ?_⟩, hX⟩
  rw [hJ]
  exact congrArg (record.pair (ket r)) (F.column (a,z) u)

def receiverTruncate (A : Layout k) (Q : Mask) (a : A.Ports → ℕ) : A.Ports → ℕ :=
  fun j => if A.inMask Q j then a j else 0

def receiverFlags (A : Layout k) (Q : Mask) (y : A.Keys → Bool) : A.Keys → Bool :=
  fun j => if ∃ i ∈ Q, ∃ r, j.2 = some (i,r) then y j else true

def receiverUntouched (A : Layout k) (Q : Mask) (a b : A.Ports → ℕ) (y z : A.Keys → Bool) : Prop :=
  (∀ i, ¬A.inMask Q i → a i = b i) ∧
    (∀ j, (∀ i ∈ Q, ∀ r, j.2 ≠ some (i,r)) → y j = z j)

private theorem receiverSelected_truncate (A : Layout k) (Q : Mask) (a : A.Ports → ℕ)
    (y : A.Keys → Bool) :
    (survivorReceiverIndex A Q (receiverTruncate A Q a, receiverFlags A Q y)).1 =
      (survivorReceiverIndex A Q (a,y)).1 := by
  funext i
  exact ite_eq_left i.property

private theorem receiverRest_eq (A : Layout k) (Q : Mask) (a b : A.Ports → ℕ) (y z : A.Keys → Bool) :
    (survivorReceiverIndex A Q (a,y)).2 = (survivorReceiverIndex A Q (b,z)).2 ↔
      receiverUntouched A Q a b y z ∧
      (survivorReceiverIndex A Q (receiverTruncate A Q a, receiverFlags A Q y)).2 =
        (survivorReceiverIndex A Q (receiverTruncate A Q b, receiverFlags A Q z)).2 := by
  rw [receiverOther_eq, receiverOther_eq]
  constructor
  · rintro ⟨hflag,hnum⟩
    refine ⟨⟨fun j hj => hnum j ?_, fun j _ => congrFun hflag j⟩, ?_, ?_⟩
    · rintro ⟨i,hi,rfl⟩
      exact hj hi
    · rw [hflag]
    · intro j hj
      rw [receiverTruncate, receiverTruncate, hnum j hj]
  · rintro ⟨⟨hout,hflags⟩,hflag,hnum⟩
    refine ⟨funext fun j => ?_, fun j hj => ?_⟩
    · by_cases h : ∃ i ∈ Q, ∃ r, j.2 = some (i,r)
      · have he := congrFun hflag j
        simpa only [receiverFlags, h, ite_true] using he
      · exact hflags j (fun i hi r he => h ⟨i,hi,r,he⟩)
    · by_cases h : A.inMask Q j
      · simpa only [receiverTruncate, h, ite_true] using hnum j hj
      · exact hout j h

theorem receiverOccupation_matrix (A : Layout k) (Q : Mask)
    {ports : Columns B (RegisterIndex A)} (F : StationColumnFactor ports (survivorReceiverIndex A Q))
    (X : Op (SurvivorNumber k Q)) :
    ∃ f : RegisterIndex A → RegisterIndex A → ℂ, ∀ a b y z u v,
      ⟪ports.V (a,y) u, F.split.left.pull X (ports.V (b,z) v)⟫_ℂ =
        if receiverUntouched A Q a b y z then
          f (receiverTruncate A Q a, receiverFlags A Q y)
            (receiverTruncate A Q b, receiverFlags A Q z) * ⟪u,v⟫_ℂ
        else 0 := by
  let e := survivorReceiverIndex A Q
  let f (p q : RegisterIndex A) :=
    if (e p).2 = (e q).2 then ⟪stationCountBasis _ (e p).1, X (stationCountBasis _ (e q).1)⟫_ℂ else 0
  refine ⟨f, fun a b y z u v => ?_⟩
  rw [← F.column (a,y) u, ← F.column (b,z) v, F.split.first, F.split.inner, F.restSplit.inner,
    stationBasis_inner]
  dsimp only [f]
  rw [receiverSelected_truncate, receiverSelected_truncate]
  by_cases hu : receiverUntouched A Q a b y z
  · rw [ite_eq_left hu]
    by_cases h : (e (a,y)).2 = (e (b,z)).2
    · rw [ite_eq_left h, ite_eq_left ((receiverRest_eq A Q a b y z).mp h).2, one_mul]
    · rw [ite_eq_right h, ite_eq_right (fun hn => h ((receiverRest_eq A Q a b y z).mpr ⟨hu,hn⟩)),
        zero_mul, mul_zero]
  · rw [ite_eq_right hu, ite_eq_right (fun h => hu ((receiverRest_eq A Q a b y z).mp h).1),
      zero_mul, mul_zero]

theorem receiverOccupation_flag_commute (A : Layout k) (Q : Mask)
    {ports : Columns B (RegisterIndex A)} (F : StationColumnFactor ports (survivorReceiverIndex A Q))
    (X : Op (SurvivorNumber k Q)) (j : A.Keys) (Y : Op B) (hY : Flag A ports j Y) :
    Commute Y (F.split.left.pull X) := by
  let e := survivorReceiverIndex A Q
  have hAct (s : SurvivorReceiverRest A Q) (u : ports.rem.E) (z : (SurvivorNumber k Q).E) :
      Y (F.split.pair z (F.restSplit.pair (stationCountBasis _ s) u)) =
        if s.2 j then F.split.pair z (F.restSplit.pair (stationCountBasis _ s) u) else 0 := by
    let V := pairWith F.split (F.restSplit.pair (stationCountBasis _ s) u)
    have h (n : SurvivorPorts k Q → ℕ) :
        Y (V (stationCountBasis _ n)) = if s.2 j then V (stationCountBasis _ n) else 0 := by
      let p := e.symm (n,s)
      have hp : e p = (n,s) := Equiv.apply_symm_apply _ _
      have hk := F.column p u
      change F.split.pair (stationCountBasis _ (e p).1)
        (F.restSplit.pair (stationCountBasis _ (e p).2) u) = ports.V p u at hk
      rw [hp] at hk
      change V (stationCountBasis _ n) = ports.V p u at hk
      rw [hk]
      have hflag : p.2 j = s.2 j := congrArg (fun q => q.2.2 j) hp
      rcases hP : p with ⟨p₁,p₂⟩
      rw [hP] at hflag
      rw [← hflag]
      exact hY p₁ p₂ u
    change Y (V z) = if s.2 j then V z else 0
    by_cases hs : s.2 j = true
    · have hEq : Y.comp V = V := onTotal (QG.Spectral.basisTotal (stationCountBasis _))
        (fun n => by simpa only [ContinuousLinearMap.comp_apply, ite_eq_left hs] using h n)
      simpa only [ContinuousLinearMap.comp_apply, ite_eq_left hs] using DFunLike.congr_fun hEq z
    · have hEq : Y.comp V = 0 := onTotal (QG.Spectral.basisTotal (stationCountBasis _))
        (fun n => by simpa only [ContinuousLinearMap.comp_apply, ite_eq_right hs, zero_apply] using h n)
      simpa only [ContinuousLinearMap.comp_apply, ite_eq_right hs, zero_apply] using DFunLike.congr_fun hEq z
  apply onTotal (columnTotal ports)
  rintro ⟨p,u⟩
  change (Y * F.split.left.pull X) (ports.V p u) = (F.split.left.pull X * Y) (ports.V p u)
  rw [← F.column p u, mul_apply_eq_comp, mul_apply_eq_comp, F.split.first, hAct, hAct]
  split
  · rw [F.split.first]
  · rw [map_zero]

variable {c : Constants} {x : Realized c} {w : Field x} {S : History → Tangent}
  {e : QG.Canonical.Background x} {χ : Test} {b C L : ℝ} {ℋ : Harmonics}
  {P : Prior e χ b ℋ} {A : Slots P k} {T : PilotPlan w P N L C}

theorem receiverOccupation_access (D : Reader w S A T) {Q : Mask}
    (F : SurvivorReceiverFactors A.layout Q D.ports D.record)
    (hF : ∀ X, F.input.left.pull X = D.record.right.pull (F.equipment.split.left.pull X)) :
    Accessible (memoryAlgebra D Q) F.input.left.pull := by
  intro X
  rw [hF]
  obtain ⟨f,hf⟩ := receiverOccupation_matrix A.layout Q F.equipment X
  refine fun U hU => (hU _ (Or.inl (Or.inr ⟨_,⟨f,?_⟩,rfl⟩))).symm
  intro a b y z u v
  rw [hf]
  by_cases h : receiverUntouched A.layout Q a b y z
  · rw [ite_eq_left h]
    unfold receiverUntouched at h
    rw [ite_eq_left h]
    congr 1
  · rw [ite_eq_right h]
    unfold receiverUntouched at h
    rw [ite_eq_right h]

end QG.Scalar.Measurements.Stations
