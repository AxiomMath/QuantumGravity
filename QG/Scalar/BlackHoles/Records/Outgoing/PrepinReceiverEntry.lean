import QG.Scalar.BlackHoles.Records.Outgoing.PrepinGuidePulses
import QG.Scalar.BlackHoles.Records.Memory.JoinOldTrainMean
import QG.Scalar.BlackHoles.Records.OpticalTransport.FlightReachedReceiverGrid

/-! The original old receipt carries a freshly empty receiver at the pin date. -/

noncomputable section

open Set
open scoped Classical InnerProductSpace

namespace QG.Scalar.Records

open ScalarModel ScalarModel.Null ScalarModel.BH ScalarModel.BH.Driven ScalarModel.RecordTape Witness
open QG.Canonical.BodyLaunch QG.Canonical.BH.Driven QG.Canonical.RelayBank

variable {c : Constants} {x : Realized c} {w : ScalarModel.Field x} {j : ℝ}
variable {F : Barrier} {f : Factors x} {B : QG.Canonical.BH.System w f j F}
variable {i : Bool} {R : ℝ} {b : Radius} {d : Mesh} {p : Body.Calibration b}
variable {M : Body.Assignment f p} {A : QG.Canonical.BH.Occupation B} {h : R ≥ A.first}
variable {ε C δ : ℝ} {Q : Plan M A i h d ε C δ} {r : Q.Settings}

/-- All coherent old-register inputs have the same native fresh vacuum. -/
theorem oldReceiptMemory_freshVacuum (V : Run Q r) (q : ℝ)
    (u : (OldRegister Q.radiation).E) :
    ∃ old : V.oldReceipt.guides.old.E,
      V.oldReceipt.memory q u =
        V.oldReceipt.guides.split.pair old V.oldReceipt.guides.freshFock.vacuum := by
  obtain ⟨e, _, hcode⟩ := oldMemory_frame_expansion V q
  let row (a : OldString Q.radiation) :=
    (V.oldReceipt.memoryFrame.columns q).V
      (fun j => ∑ l : OldIndex Q.radiation, if V.oldReceipt.recorded l = j then (a l).val else 0) e
  let J := pairWith V.oldReceipt.guides.split V.oldReceipt.guides.freshFock.vacuum
  refine ⟨∑ a : OldString Q.radiation, ⟪ket a, u⟫_ℂ • row a, ?_⟩
  rw [hcode u]
  change (∑ a : OldString Q.radiation, ⟪ket a, u⟫_ℂ • J (row a)) =
     J (∑ a : OldString Q.radiation, ⟪ket a, u⟫_ℂ • row a)
  simp only [map_sum, map_smul]

/-- The reached grid uses the literal old stock of the original run on
the blank label. In particular the date of the empty fresh modes is free. -/
theorem oldStock_eq_reachedReceiverSpectator (V : Run Q r) (hR : 0 < R)
    (hgap : 1 < guideWidth d R * gap d R) {ι : Type}
    (dates : Q.timing.Port → ℝ) (z : ReachedPacketLabel Q.timing ι)
    (hc : ∀ u, z.guideCount u = 0) (hd : z.digit = 0)
    (q : ℝ) (u : (Dits Q.load.old).E) :
    ∃ old : V.oldReceipt.guides.old.E,
      reachedReceiverSpectator (J := V.pulses.joint.registers) (hR := hR)
        V.oldReceipt.guides hgap (fun _ _ => 0) old V.pulses.joint.registers.aux dates z =
        V.oldStock q u := by
  obtain ⟨old, hstock⟩ := oldReceiptMemory_freshVacuum V q (V.inverse.oldInput u)
  refine ⟨old, ?_⟩
  rw [reachedReceiverSpectator_blank V.oldReceipt.guides hgap old _ dates z hc,
    hd, ← hstock]
  rfl

/-- The old receipt's vacuum in the remaining internal factors is unit
because it is the factor used in the original normalized hardware stock. -/
theorem oldReceiptVacuum_norm (V : Run Q r) : ‖V.oldReceipt.vacuum‖ = 1 := by
  have hn := Q.base.norm
  rw [V.oldReceipt.stock, pairNorm, LinearIsometry.norm_map, ket,
    (EuclideanSpace.basisFun (OldString Q.radiation) ℂ).norm_eq_one, one_mul] at hn
  exact hn

/-- At the physical pin-entrance date the completed receipt sits at the
unarmed, loan-up, zero-stock row. The body discrepancy is exactly the
original grid-action error, with the old-register norm included. -/
theorem oldReceiptOrbit_gridEntry_error (V : Run Q r) {ρ : ℝ}
    (hρ : ρ ∈ Icc (-width R) (width R))
    (u : (Dits Q.load.old).E) (v : (Dits Q.load.rem).E) :
    let q := loadTime R + 2
    let col := placed Q.base (x.J (Q.level.V Q.start (V.gridEntry q ρ v) x.o))
      (V.commands.portBank.sector false true 0 (V.oldStock (q - ρ) u)) Q.base.frame.initial
    ‖oldReceiptOrbit V ρ (Q.load.split.pair u v) q - col‖ ≤ δ * ‖v‖ * ‖u‖ := by
  let q := loadTime R + 2
  dsimp only
  rw [oldReceiptOrbit_after V ρ _ V.commands.begin.2, V.oldReceipt.afterAction,
    V.oldStockAction]
  let stock := V.line.system.pair
    (V.oldReceipt.memory (q - ρ) (V.inverse.oldInput u)) V.oldReceipt.vacuum
  let L := (pairWith Q.base.kit.split (Q.base.extras.pair stock Q.base.frame.initial)).comp
    x.J.toLinearIsometry.toContinuousLinearMap
  let a := Q.load.frame.divide.pair V.oldReceipt.empty (V.commands.row.bodyAt q ρ v)
  let b := Q.level.V Q.start (V.gridEntry q ρ v) x.o
  change ‖Q.base.placed (L a) - Q.base.placed (L b)‖ ≤ _
  rw [← map_sub, Q.base.placed.norm_map, ← map_sub]
  change ‖Q.base.kit.split.pair (x.J (a - b))
      (Q.base.extras.pair stock Q.base.frame.initial)‖ ≤ _
  rw [pairNorm, x.J.norm_map, pairNorm, Q.base.frame.prepared.1, mul_one]
  have hn : ‖stock‖ = ‖u‖ := by
    simp only [stock, pairNorm, LinearIsometry.norm_map, oldReceiptVacuum_norm, mul_one]
  rw [hn]
  exact mul_le_mul_of_nonneg_right (V.gridAction ρ hρ v) (norm_nonneg _)

def prepinReceiverLabel (Q : Plan M A i h d ε C δ) (ι : Type) :
    VaryingInletLabel Q.timing ι (2 * guard d R) :=
  ⟨⟨0, 0, 0, 0, 0⟩, by simp [ReachedPacketLabel.total, packetOccupationCount]⟩

/-- Empty soft packet word, relay stock, fresh occupations and counter
produce the original unarmed old-stock row on every admitted body axis. -/
theorem oldReceiptPin_gridBasis (V : Run Q r) (hR : 0 < R)
    (hgap : 1 < guideWidth d R * gap d R)
    {ι : Type} [Fintype ι] (P : HousingPacketFamily c R ι)
    (dates : Q.timing.Port → ℝ) (s : ℝ) (u : (Dits Q.load.old).E) :
    ∃ old : V.oldReceipt.guides.old.E, ∀ l : Fin (D d R Q.start),
      reachedReceiverGridSynthesis (J := V.pulses.joint.registers) (hR := hR)
        V.oldReceipt.guides hgap (fun _ _ => 0) old V.pulses.joint.registers.aux
        V.commands.housing P dates (some ⟨⟨Q.start, Nat.lt_succ_self _⟩, l⟩) false
        Q.base.frame.initial (ket (prepinReceiverLabel Q ι)) =
      placed Q.base (x.J (Q.level.V Q.start (ket l) x.o))
        (V.commands.portBank.sector false true 0 (V.oldStock s u)) Q.base.frame.initial := by
  obtain ⟨old, hold⟩ := oldStock_eq_reachedReceiverSpectator V hR hgap dates
    (prepinReceiverLabel Q ι).val (fun _ => rfl) rfl s u
  refine ⟨old, fun l => ?_⟩
  change varyingInletSynthesis V.commands.housing P
    (some ⟨⟨Q.start, Nat.lt_succ_self _⟩, l⟩) false
    (fun z => reachedReceiverGridSpectator (J := V.pulses.joint.registers) (hR := hR)
      V.oldReceipt.guides hgap (fun _ _ => 0) old V.pulses.joint.registers.aux dates z.val)
    Q.base.frame.initial (EuclideanSpace.basisFun _ ℂ (prepinReceiverLabel Q ι)) = _
  refine (varyingInletSynthesis_basis V.commands.housing P _ _ _ _ _).trans ?_
  have htail : ∀ a, (FlightReceiverGuideWord.counts
      (fun _ _ => 0 : FlightReceiverGuideWord Q.timing) a).2 =
        (prepinReceiverLabel Q ι).val.guideTail a := by
    simp [FlightReceiverGuideWord.counts, prepinReceiverLabel]
  have ha : loanUp d R (some (⟨⟨Q.start, Nat.lt_succ_self _⟩, l⟩ : LevelIndex d R Q.start)) =
      true := decide_eq_true Q.admissionLoan
  have hs : reachedReceiverGridSpectator (J := V.pulses.joint.registers) (hR := hR)
      V.oldReceipt.guides hgap (fun _ _ => 0) old V.pulses.joint.registers.aux dates
      (prepinReceiverLabel Q ι).val = V.oldStock s u := by
    rw [reachedReceiverGridSpectator, ite_eq_left htail, hold]
  rw [hs]
  simp only [varyingInletColumn, JointColumn.vector, JointColumn.field, prepinReceiverLabel,
    housingPacketSoft_zero, V.commands.housing.vacuum, ha, placed]

/-- At the pin the original rounded body coefficients synthesize the
unarmed reached receiver, with precisely the inherited body error. This
allows arbitrary coherent body amplitudes for the given old input. -/
theorem oldReceiptOrbit_reachedReceiver_error (V : Run Q r) (hR : 0 < R)
    (hgap : 1 < guideWidth d R * gap d R)
    {ι : Type} [Fintype ι] (P : HousingPacketFamily c R ι)
    (dates : Q.timing.Port → ℝ) {ρ : ℝ} (hρ : ρ ∈ Icc (-width R) (width R))
    (u : (Dits Q.load.old).E) (v : (Dits Q.load.rem).E) :
    let q := loadTime R + 2
    ∃ old : V.oldReceipt.guides.old.E,
      ‖oldReceiptOrbit V ρ (Q.load.split.pair u v) q -
        ∑ l : Fin (D d R Q.start), ⟪ket l, V.gridEntry q ρ v⟫_ℂ •
          reachedReceiverGridSynthesis (J := V.pulses.joint.registers) (hR := hR)
            V.oldReceipt.guides hgap (fun _ _ => 0) old V.pulses.joint.registers.aux
            V.commands.housing P dates (some ⟨⟨Q.start, Nat.lt_succ_self _⟩, l⟩)
            false Q.base.frame.initial (ket (prepinReceiverLabel Q ι))‖ ≤ δ * ‖v‖ * ‖u‖ := by
  let q := loadTime R + 2
  let s : Fin (Q.start + 1) := ⟨Q.start, Nat.lt_succ_self _⟩
  let stock := V.commands.portBank.sector false true 0 (V.oldStock (q - ρ) u)
  let H := V.commands.housing
  let F := H.product.toContinuousLinearMap.comp
    ((pairWith H.split H.softVacuum).comp (H.level s).toContinuousLinearMap)
  let L := (Q.base.placed.toLinearIsometry.toContinuousLinearMap.comp
    (pairWith Q.base.kit.split (Q.base.extras.pair stock Q.base.frame.initial))).comp
    (x.J.toLinearIsometry.toContinuousLinearMap.comp F)
  have hrow (a : (Level d R Q.start).E) :
      L a = placed Q.base (x.J (Q.level.V Q.start a x.o)) stock Q.base.frame.initial := by
    change placed Q.base (x.J (H.product (H.split.pair (H.level s a) H.softVacuum)))
      stock Q.base.frame.initial = _
    rw [H.identified, H.vacuum]
  obtain ⟨old, hold⟩ := oldReceiptPin_gridBasis V hR hgap P dates (q - ρ) u
  refine ⟨old, ?_⟩
  let W (l : Fin (D d R Q.start)) :=
    reachedReceiverGridSynthesis (J := V.pulses.joint.registers) (hR := hR)
      V.oldReceipt.guides hgap (fun _ _ => 0) old V.pulses.joint.registers.aux
      H P dates (some ⟨s, l⟩) false Q.base.frame.initial (ket (prepinReceiverLabel Q ι))
  have hWV (l : Fin (D d R Q.start)) : W l = L (ket l) :=
    (hold l).trans (hrow (ket l)).symm
  change ‖oldReceiptOrbit V ρ (Q.load.split.pair u v) q -
    ∑ l, ⟪ket l, V.gridEntry q ρ v⟫_ℂ • W l‖ ≤ _
  simp only [hWV, ← map_smul L]
  rw [← map_sum L]
  have hsum := (EuclideanSpace.basisFun (Fin (D d R Q.start)) ℂ).sum_repr' (V.gridEntry q ρ v)
  change (∑ l : Fin (D d R Q.start), ⟪ket l, V.gridEntry q ρ v⟫_ℂ • ket l) = _ at hsum
  rw [hsum]
  rw [hrow]
  exact oldReceiptOrbit_gridEntry_error V hρ u v

end QG.Scalar.Records
