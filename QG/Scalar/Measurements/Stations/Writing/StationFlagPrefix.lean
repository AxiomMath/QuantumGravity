import QG.Scalar.Measurements.Stations.Pulses.StationBankInvariant
import QG.Scalar.Measurements.Stations.Readout.ReaderEvolution

/-! Flag stock support on all powered prefixes and waits of the actual
writer and reader, with the original unnormalized record branches. -/

noncomputable section
open Set
open scoped Classical InnerProductSpace

namespace QG.Scalar.Measurements.Stations
open QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.Shares QG.Canonical QG.Canonical.Stations QG.Recognition
open QG.ScalarModel.Stations (Record envelope)

set_option autoImplicit false

private theorem isometry_mono {H K : Hilbert} (V : Iso H K) {P Q : Op K} (h : P ≤ Q) :
    isometry V P ≤ isometry V Q := by
  apply sub_nonneg.mp
  have hPos := ContinuousLinearMap.nonneg_iff_isPositive.mp (sub_nonneg.mpr h)
  have hComp := ContinuousLinearMap.nonneg_iff_isPositive.mpr (hPos.adjoint_conj V.toContinuousLinearMap)
  simpa only [isometry, oneKraus, ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub] using hComp

private theorem isometry_one {H K : Hilbert} (V : Iso H K) : isometry V 1 = 1 := by
  apply operatorDiag
  intro v
  change ⟪v, V.toContinuousLinearMap.adjoint (V v)⟫_ℂ = ⟪v, v⟫_ℂ
  rw [ContinuousLinearMap.adjoint_inner_right]
  exact V.inner_map_map v v

private theorem stationEnvelope_commutes {c : Constants} {H : Hilbert} {Q G : Op H}
    (hQ : Commute Q G) (L s σ : ℝ) (h : ℝ → ℝ) (t : ℝ) :
    Commute Q (envelope c L s σ h G t) := by
  unfold envelope
  split
  · exact hQ.smul_right _
  · exact Commute.zero_right _

private theorem stationEvolved_pull_fixed {c : Constants} {x : Realized c} {P : Apparatus x}
    {V : ℝ → Op P.H} {a b : ℝ} {U : ℝ → Unitary P.H P.H}
    (hU : Evolved P V a b U) (hV : ContinuousOn V (Icc a b)) (Q : Op P.H)
    (hFree : ∀ s, Commute Q (unitaryOp (P.free s)))
    (hDrive : ∀ s ∈ Icc a b, Commute Q (V s)) {t : ℝ} (ht : t ∈ Icc a b) : pullOp (U t) Q = Q := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hV
  exact stationPullOp_of_commutes
    (stationEvolved_commutes hU (le_max_right B 0) (fun s hs => (hB s hs).trans (le_max_left B 0))
      Q hFree hDrive ht)

variable {c : Constants} {x : Realized c} {w : Field x} {S : History → Tangent}
  {e : Canonical.Background x} {b : ℝ} {χ : Test} {H : Harmonics} {P : Prior e χ b H}
  {N : ℕ} {L C : ℝ} {k : Scale N} {A : Slots P k} {C₅ : Encoder} {E : Code k C₅} {θ : P.box}

private theorem writerFlagPrefix_start (W : Writer w S P A E θ L C) :
    W.start (W.lab.split.right.pull W.flagStock.projection) = 1 := by
  have hIn : isometry W.encoded W.flagIncoming.projection = 1 := by
    rw [← W.encodedPull]
    exact W.flagStockStart
  have hBank : W.ports W.flagStock.projection = 1 := by
    rw [W.encodedPull]
    apply le_antisymm
    · exact (isometry_mono W.encoded (stationBankProjection_le_one W.flagStock)).trans_eq (isometry_one _)
    · exact hIn ▸ isometry_mono W.encoded (stationIncomingProjection_le_bank W.flagStock)
  simpa only [W.lab.split.left.total, one_mul, readOne, hBank, one_smul] using
    W.initial.2.2 (1 : Op x.H) W.flagStock.projection

theorem stationWriterFlagPrefixes (W : Writer w S P A E θ L C) :
    let Q := W.lab.split.right.pull W.flagStock.projection
    (∀ t ∈ Icc 0 (3*L*W.σ), W.powerPrefix t Q = 1) ∧
    ∀ t ∈ Icc (3*W.σ) P.time, W.readAt t Q = 1 := by
  let Q := W.lab.split.right.pull W.flagStock.projection
  have hp : pulse W.h W.σ := W.length.2.2.1
  have hV : Continuous W.F := by
    rw [W.program]
    exact (stationEnvelope_smooth hp L (2 * W.σ) _).continuous
  have hDrive (s : ℝ) : Commute Q (W.F s) := by
    rw [W.program]
    apply stationEnvelope_commutes
    exact Commute.sum_right _ _ Q fun j _ =>
      (Commute.one_right Q).add_right
        (stationBank_cut_commutes W.flagStock W.T (W.flagExchange j) (W.cuts j).1)
  have hFree (s : ℝ) := stationBank_free_commutes W.flagStock s
  have hPrefix {t : ℝ} (ht : t ∈ Icc 0 (3 * L * W.σ)) : pullOp (W.U t) Q = Q :=
    stationEvolved_pull_fixed W.actual hV.continuousOn Q hFree (fun s _ => hDrive s) ht
  refine ⟨fun t ht => ?_, fun t _ => ?_⟩
  · change W.start (pullOp (W.U t) Q) = 1
    rw [hPrefix ht, writerFlagPrefix_start W]
  · change W.start (pullOp (W.U (3 * L * W.σ)) (pullOp (W.lab.free (L * (t - 3 * W.σ))) Q)) = 1
    rw [stationPullOp_of_commutes (hFree _), hPrefix ⟨W.actual.1, le_rfl⟩, writerFlagPrefix_start W]

variable {T : PilotPlan w P N L C}

private theorem receiverFlagPrefix_start (D : Reader w S A T) (M : Mask) (r : Record) :
    D.init (D.lab.split.right.pull (D.flagStock M r).projection) = 1 := by
  obtain ⟨z, _, hz⟩ := D.flagStockStart
  let B := D.flagStock M r
  have hfix : B.projection (D.flagIncoming.column 0 z) = D.flagIncoming.column 0 z := by
    rw [← B.incoming_column, B.projection_column (fun _ _ => rfl)]
  have hStock : D.stock.read B.projection = 1 := by
    rw [hz, show ev (D.flagIncoming.column 0 z) B.projection = ev (D.flagIncoming.column 0 z) 1 from by
      unfold ev
      rw [hfix, one_apply_eq_self], ← hz, readOne]
  simpa only [D.lab.split.left.total, one_mul, hStock, one_smul] using D.supply.2 (1 : Op x.H) B.projection

theorem stationReceiverFlagPrefixes (D : Reader w S A T) (W : Writer w S P A E θ L C)
    (M : Mask) (r : Record) (hr : r ∈ T.records) {t : ℝ} (ht : t ∈ Icc (L*T.finish) (L*P.time)) :
    let branch := receivePowerPrefix D W M r t
    branch (D.lab.split.right.pull (D.flagStock M r).projection) = branch 1 := by
  let B := D.flagStock M r
  let Q := D.lab.split.right.pull B.projection
  have hV : Continuous (receiveDrive D M r) := by
    unfold receiveDrive authorizedSwitch
    apply continuous_finsetSum
    intro i _
    split
    · exact (stationEnvelope_smooth D.pulseLaw L (D.date r i) _).continuous
    · exact continuous_const
  have hDrive (s : ℝ) : Commute Q (receiveDrive D M r s) := by
    unfold receiveDrive authorizedSwitch
    apply Commute.sum_right
    intro i _
    split
    · apply stationEnvelope_commutes
      exact (Commute.one_right Q).add_right
        (stationBank_cut_commutes B (D.frame r i) (D.flagExchange M r hr i)
          (readerRetune_selfAdjoint (D.retune M r i) (D.setup r hr i).2.2.2.1))
    · exact Commute.zero_right _
  have hPrefix := stationEvolved_pull_fixed (D.evolve M r hr) hV.continuousOn
    Q (stationBank_free_commutes B) (fun s _ => hDrive s) ht
  have hOne : pullOp (D.U M r t) 1 = 1 := stationPullOp_of_commutes (Commute.one_left _)
  obtain ⟨I, hI⟩ := D.supply.1
  have hInit : D.init 1 = 1 := (hI 1).trans I.total
  change (atPilot T W) (oneKraus (T.outcome r) (D.init (pullOp (D.U M r t) Q))) =
    (atPilot T W) (oneKraus (T.outcome r) (D.init (pullOp (D.U M r t) 1)))
  rw [hPrefix, hOne, hInit, receiverFlagPrefix_start D M r]

end QG.Scalar.Measurements.Stations
