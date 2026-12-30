import QG.Scalar.Laboratory.Communication.WorkingSpace.MeterOrders
import QG.Scalar.Laboratory.Communication.WorkingSpace.WriterGraph
import QG.Scalar.Laboratory.Communication.Offers.DialList

/-! Uniform graph prices for the full ordinary programme list. -/

noncomputable section

open Set
open scoped Classical

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Boson Canonical.Timing Canonical.InstalledSupply
open QG.Scalar.Laboratory StageLayout

set_option autoImplicit false

/-- All ordinary programme rows have a common graph price at each output
order, from the field orders, the prices of the elementary occupation units,
and the prices of the ordinary pilot displacement lines. -/
theorem Equipment.ordinaryRows_rowOrders {c : Constants} {x : Realized c} {w : Field x} {j n : ℕ}
    (A : Equipment w (physicalS j) n) (E : Spectrum x.H) (hE : E.nonnegative)
    (hQ : PlanePrice.FieldOrders E (fun i => w.freeΦ (A.modes.q i)))
    (hP : PlanePrice.FieldOrders E (fun i => w.freeΦ (A.modes.p i)))
    (hUnits : ∀ m, ∃ (d : ℕ) (C : ℝ), 1 ≤ C ∧ OccupationSeries.UnitPrices E A.D.toColumns m d C)
    (hAxis : ∀ m, ∃ (d : ℕ) (C : ℝ), 1 ≤ C ∧ ∀ i a,
      RowPrice E m m (C * (1 + |a|) ^ d) (unitaryOp (A.B.displacement (a • A.modes.q i)))) :
    RowOrders E A.ordinaryRows := by
  have hL (i : StageIndex n) : ladderAt A.D.toColumns (LinearIsometryEquiv.refl ℂ x.H.E)
      (w.freeΦ (A.modes.q i)) (w.freeΦ (A.modes.p i)) i := by
    intro a v
    simpa only [LinearIsometryEquiv.coe_refl, id_eq] using A.D.ladder i a v
  have hWriter := WriterGraph.rowOrders hE hL hQ hP hUnits
    (V := {W | WriterGraph.Supported A.D.toColumns W}) (fun _ hW => hW)
  intro m
  obtain ⟨k, hmk, B, hB, hWrite⟩ := hWriter m
  obtain ⟨dIn, CIn, hCIn, hAxisIn⟩ := hAxis k
  obtain ⟨dOut, COut, hCOut, hAxisOut⟩ := hAxis m
  obtain ⟨GIn, hGIn, GOut, hGOut, hMeter⟩ := MeterWriter.rows_uniform_rowPrice n dIn dOut A.positive
  let K := B * max (GIn * CIn ^ 10) (GOut * COut ^ 10)
  have hK : 1 ≤ K := one_le_mul_of_one_le_of_one_le hB <|
    (one_le_mul_of_one_le_of_one_le hGIn (one_le_pow₀ hCIn)).trans (le_max_left _ _)
  refine ⟨k, hmk, K, hK, ?_⟩
  intro R hR
  have price {P : Pilot (StageIndex n)} (M : LabJointPilotMeters A.modes P)
      (tag : ℤ) (W : Iso x.H x.H) (hW : WriterGraph.Supported A.D.toColumns W.toContinuousLinearMap)
      (h : R ∈ (MeterWriter.mk M.ordinary tag W).rows n (physicalS j)) :
      RowPrice E k m K R ∧ RowPrice E k m K R.adjoint := by
    obtain ⟨hWriteFor, hWriteAdj⟩ := hWrite W.toContinuousLinearMap hW
    exact hMeter E hE hmk hB hCIn hCOut ⟨M.ordinary, tag, W⟩
      (fun i => w.freeΦ (A.modes.q (P i))) M.ordinary_axes
      (fun i a => A.B.displacement (a • A.modes.q (P i)))
      (fun i => Fields.field_ordinary x A.a A.B A.b A.hx w (A.modes.skew.1 (P i)).1)
      (fun i a => hAxisIn (P i) a) (fun i a => hAxisOut (P i) a)
      hWriteFor hWriteAdj (physicalS j) R h
  obtain ⟨M, hM, hR⟩ := mem_iUnion₂.mp hR
  rcases hM with ((((hMain | hStandby) | hPaired) | hMemory) | hRecord)
  · obtain ⟨⟨s, l⟩, rfl⟩ := hMain
    exact price (A.source s) (mainTag s) _
      (WriterGraph.pressed_supported A.D.toColumns (origin s) (Equipment.origin_live s) l) hR
  · obtain ⟨⟨z, direct, l⟩, rfl⟩ := hStandby
    exact price (A.trialMeter z direct) _ _
      (WriterGraph.pressed_supported A.D.toColumns (station (if direct then 1 else 0)) (station_live _) l) hR
  · obtain ⟨⟨z, direct, l⟩, rfl⟩ := hPaired
    exact price (A.trialMeter z direct) _ _
      (WriterGraph.pressed_supported A.D.toColumns
        (if direct then port (z.site.trial == .sender) .entry else side (z.site.trial == .sender))
        (by cases direct <;> exact rail_live _) l) hR
  · obtain ⟨⟨z, last, l⟩, rfl⟩ := hMemory
    exact price (A.trialMeter z true) _ _
      (WriterGraph.pressed_supported A.D.toColumns
        (port (z.site.trial == .sender) (if last then .second else .first)) (rail_live _) l) hR
  · obtain ⟨⟨z, last, l⟩, rfl⟩ := hRecord
    let sender := z.site.trial == .sender
    have hW : Function.Injective (Function.uncurry (writers (n := n) sender last)) :=
      fun a b he => congrArg Prod.snd (writers_injective sender (a₁ := (last, a)) (a₂ := (last, b)) he)
    exact price (A.trialMeter z true) _ _
      (WriterGraph.record_supported A.D.toColumns (writers sender) last hW l) hR

end QG.Scalar.Measurements.Laboratory
