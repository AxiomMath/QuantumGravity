import QG.Scalar.Measurements.Stations.Pulses.StationWaitedAxes

/-! Weak count coordinates survive a later disjoint waited exchange. -/

noncomputable section

open scoped Classical Matrix InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Shares QG.Recognition QG.Witness QG.Canonical.StationFlags
open private pair_left_total from QG.Scalar.BlackHoles.Records.Memory.Triangle
open private stationColumns_total from QG.Scalar.Measurements.Stations.QuantumFields.StationExchangeColumns
open private stationPortAxes_bounded_apply stationPortAxes_ladder
  from QG.Scalar.Measurements.Stations.Pulses.StationPortAxes
open private stationWaited_commutes from QG.Scalar.Measurements.Stations.Pulses.StationWaitedAxes

set_option autoImplicit false

private theorem stationCountWaited_commuteAdjoint {Y : Hilbert}
    (W : Unitary Y Y) {C : Op Y} (h : Commute (unitaryOp W) C) :
    Commute (unitaryOp W) C.adjoint := by
  have hs : Commute (unitaryOp W.symm) C.adjoint := by
    have hs := h.star_star
    change Commute (unitaryOp W).adjoint C.adjoint at hs
    rwa [show (unitaryOp W).adjoint = unitaryOp W.symm from W.adjoint_eq_symm] at hs
  show unitaryOp W * C.adjoint = C.adjoint * unitaryOp W
  apply ContinuousLinearMap.ext
  intro u
  change W (C.adjoint u) = C.adjoint (W u)
  apply W.symm.injective
  have ht : W.symm (C.adjoint (W u)) = C.adjoint (W.symm (W u)) :=
    DFunLike.congr_fun hs.eq (W u)
  simpa only [LinearIsometryEquiv.symm_apply_apply] using ht.symm

variable {c : Constants} {x : Realized c} {w : Field x}
    {α β ι Key : Type} [Fintype α] [Fintype β] {lab : Apparatus x} {T : OscFrame w ι}
    {R : Columns lab.equipment (StationNumberLabel ι Key)}
    {I : Finset ι} {key : Key} {F : Unitary lab.H lab.H} {O : Op lab.H} {cap : ℕ}
    {g : ℝ → AxisIndex ↥I → Amp} {L : ℝ} {K H D Y Z : Hilbert}
    {J : Split lab.H K Y} {Q : Split x.H H Y} {B : Split lab.equipment D Y}
    {E : Submodule ℂ Z.E} {S : AxisIndex α → Module.End ℂ Z.E} {V : Unitary Z Y}

/-- A later row preserves the weak count tests on disjoint ports. -/
theorem StationCountAxes.waited {I' : Finset ι}
    {N : Matrix (AxisIndex α) (AxisIndex ↥I') ℝ} (h : StationCountAxes R B I' E S V N)
    (row : StationPulseRow (lab := lab) T R I key F O cap) (wait : StationPulseWait lab R L)
    (U : Return lab T I g) (J : Split lab.H K Y)
    (hB : ∀ X, B.left.pull X = J.left.pull (lab.split.right.pull X))
    (apart : Disjoint I I') (a t : ℝ) :
    StationCountAxes R B I' E S (V.trans (stationWaitedExchange J U F L a t)) N := by
  let W := stationWaitedExchange J U F L a t
  have hMove (A : Op lab.equipment)
      (hw : Commute (unitaryOp (stationCopyBattery lab L a t)) (lab.split.right.pull A))
      (hf : Commute (unitaryOp F) (lab.split.right.pull A)) :
      Commute (unitaryOp W) (B.left.pull A) := by
    rw [show W = stationWaitedExchange J U F L a t from rfl,
      stationWaitedExchange_op, stationWaitedCut, hB]
    exact stationPrefixIdle_commute J
      (stationWaited_commutes hw (stationPrefixReturned_commutes_equipment U A hf))
  intro u hu j s n y p q
  let m := n j.val
  let Pcap := B.left.pull (stationColumnProjection R {l | l.1 j.val ≤ m})
  let Qcap := B.left.pull (stationBoundedQuadrature R m (j.val,s))
  let column (k : ι → ℕ) (d : Key → Bool) (v : R.rem.E) (z : D.E) :=
    B.pair (R.V (k,d) v) z
  let ladder (k : ι → ℕ) (d : Key → Bool) (v : R.rem.E) (z : D.E) :=
    stationMomentStep s (k j.val) true • column (changeNumber k j.val (k j.val+1)) d v z +
      stationMomentStep s (k j.val) false • column (changeNumber k j.val (k j.val-1)) d v z
  let u' := stationMomentAxis S (N.col (j,s)) u
  have hP (k : ι → ℕ) (d : Key → Bool) (v : R.rem.E) (z : D.E) :
      Pcap (column k d v z) = if k j.val ≤ m then column k d v z else 0 := by
    dsimp only [Pcap, column]
    rw [B.first, stationColumnProjection_apply]
    by_cases hk : k j.val ≤ m
    · simp [hk]
    · simp only [Set.mem_ofPred_eq, hk, ite_false]
      exact map_zero (pairWith B z)
  have hQ (k : ι → ℕ) (d : Key → Bool) (v : R.rem.E) (z : D.E) :
      Qcap (column k d v z) = if k j.val ≤ m then ladder k d v z else 0 := by
    dsimp only [Qcap, column]
    rw [B.first]
    by_cases hk : k j.val ≤ m
    · rw [ite_eq_left hk, stationPortAxes_bounded_apply R j.val s k d v hk]
      change pairWith B z (stationPortAxes_ladder R j.val s k d v) = _
      rw [stationPortAxes_ladder, map_add, map_smul, map_smul]
      rfl
    · rw [ite_eq_right hk, stationBoundedQuadrature_apply, ite_eq_right hk]
      exact map_zero (pairWith B z)
  have hOld : Qcap.adjoint (V u) = Pcap.adjoint (V u') := by
    apply eqByTotal (pair_left_total (stationColumns_total R) B)
    rintro ⟨⟨⟨k,d⟩,v⟩,z⟩
    change ⟪column k d v z,Qcap.adjoint (V u)⟫_ℂ =
      ⟪column k d v z,Pcap.adjoint (V u')⟫_ℂ
    rw [ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right, hQ, hP]
    by_cases hk : k j.val ≤ m
    · simpa only [ite_eq_left hk] using h u hu j s k d v z
    · simp only [ite_eq_right hk, inner_zero_left]
  have hApart : j.val ∉ I := fun hj => Finset.disjoint_left.mp apart hj j.property
  have hCommP : Commute (unitaryOp W) Pcap :=
    hMove _ (wait.number a t m j.val) (stationSharpColumns_commutes_select row.columns hApart m)
  have hCommQ : Commute (unitaryOp W) Qcap :=
    hMove _ (wait.quadrature a t m (j.val,s))
      (stationSharpColumns_commutes_quadrature row.columns m (j.val,s) hApart)
  have hNew : Qcap.adjoint (W (V u)) = Pcap.adjoint (W (V u')) := calc
    _ = W (Qcap.adjoint (V u)) :=
      (DFunLike.congr_fun (stationCountWaited_commuteAdjoint W hCommQ).eq (V u)).symm
    _ = W (Pcap.adjoint (V u')) := congrArg W hOld
    _ = _ := DFunLike.congr_fun (stationCountWaited_commuteAdjoint W hCommP).eq (V u')
  have hn : n j.val ≤ m := le_rfl
  change ⟪ladder n y p q,W (V u)⟫_ℂ = ⟪column n y p q,W (V u')⟫_ℂ
  calc
    _ = ⟪Qcap (column n y p q),W (V u)⟫_ℂ := by rw [hQ, ite_eq_left hn]
    _ = ⟪column n y p q,Qcap.adjoint (W (V u))⟫_ℂ := by
      rw [ContinuousLinearMap.adjoint_inner_right]
    _ = ⟪Pcap (column n y p q),W (V u')⟫_ℂ := by
      rw [hNew, ContinuousLinearMap.adjoint_inner_right]
    _ = _ := by rw [hP, ite_eq_left hn]

end QG.Scalar.Measurements.Stations
