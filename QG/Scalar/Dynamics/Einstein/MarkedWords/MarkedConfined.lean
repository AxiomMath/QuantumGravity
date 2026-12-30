import QG.Scalar.Dynamics.Radiation.Shifts.ShiftMarked

/-! Confinement of the four marked changes in placed coordinates. -/

noncomputable section

open scoped Classical InnerProductSpace
open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Witness
open QG.Canonical.BodyPlacement
open QG.Scalar.Fields QG.Scalar.Scattering QG.Scalar.Integration
open QG.Scalar.Scattering.RadialRegistration (base)

namespace QG.Scalar.Dynamics.Radiation.ShiftRows

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096

open ContinuousLinearMap
open QG.Scalar.Microscopic.RadialEmissionBank (physicalLevels)
open private completion_expansion adjoint_expansion
  from QG.Scalar.Dynamics.Radiation.Shifts.ShiftCompletion

variable {c : Constants} {R : ShiftRows c}

private theorem unitary_change_adjoint (X : Unitary completedHilbert completedHilbert) :
    unitaryOp X.symm - 1 = (unitaryOp X - 1).adjoint := by
  rw [map_sub, show (unitaryOp X).adjoint = unitaryOp X.symm from X.adjoint_eq_symm,
    show (1 : Op completedHilbert).adjoint = 1 from star_one _]

private theorem confined_completion (hr : R.Enclosed)
    (D : QG.Scalar.Binding.BindingCompletion.Data completedHilbert) (P : Unitary completedHilbert completedHilbert)
    (hh : R.Series (unitaryOp P * D.head * unitaryOp P.symm))
    (hf : R.Series (unitaryOp P * (D.first.toContinuousLinearMap - 1) * unitaryOp P.symm))
    (hg : R.Series (unitaryOp P * (D.second.toContinuousLinearMap - 1) * unitaryOp P.symm)) :
    let X := (P.symm.trans (QG.Scalar.Binding.BindingCompletion.unitary D)).trans P
    R.Confined (unitaryOp X - 1) ∧ R.Confined (unitaryOp X.symm - 1) := by
  intro X
  constructor
  · rw [completion_expansion D P]
    have hFirst := hf.adjoint.confined hr
    have hSecond := hg.confined hr
    exact (((hh.confined hr).add hSecond).add hFirst).add (hSecond.mul hFirst)
  · rw [unitary_change_adjoint, completion_expansion D P, adjoint_expansion]
    have hFirst := hf.confined hr
    have hSecond := hg.adjoint.confined hr
    exact (((hh.adjoint.confined hr).add hSecond).add hFirst).add (hFirst.mul hSecond)

private theorem confined_enclosures (hr : R.Enclosed)
    {X : Unitary completedHilbert completedHilbert} (h : R.Enclosures X) :
    R.Confined (unitaryOp X - 1) ∧ R.Confined (unitaryOp X.symm - 1) := by
  obtain ⟨K, hK, G, hSum, hSupport⟩ := h
  have hSeries : R.Series (unitaryOp X - 1) := ⟨K, hK, ℕ, id, G, hSum, hSupport⟩
  rw [unitary_change_adjoint]
  exact ⟨hSeries.confined hr, hSeries.adjoint.confined hr⟩

private theorem confined_moving (hr : R.Enclosed) (D : QG.Scalar.Binding.MovingCompletion.Data completedHilbert)
    (P : Unitary completedHilbert completedHilbert) {K : ℝ} (hK : 1 ≤ K)
    (ho : ∀ d j v, Supported (base c) (P (D.old.level d j v)) (R.Window K j))
    (hl : ∀ d j v, Supported (base c) (P (D.late.level d j v)) (R.Window K j)) :
    let X := (P.symm.trans (QG.Scalar.Binding.MovingCompletion.unitary D)).trans P
    R.Confined (unitaryOp X - 1) ∧ R.Confined (unitaryOp X.symm - 1) :=
  confined_completion hr (QG.Scalar.Binding.MovingCompletion.completion D) P
    (R.moving_series D P hK (ho 0) (hl 0))
    (R.chain_series D.old P id hK ho) (R.chain_series D.late P id hK hl)

variable {n : ℕ} {τ : ℝ}
    {S : QG.Scalar.Binding.PrivateSchedule.Schedule (elementaryInputs c).witness QG.Scalar.Binding.radiusCalibration τ}
    {T : QG.Scalar.Binding.PrivateBinding.Table S n} {O : RegisteredReserveInputs (.marked T)}
    {A : Marked.Opening O}

/-- The marked windows confine each placed factor change and its inverse. -/
theorem MarkedWindows.confined (hr : R.Enclosed) (H : A.Bounds) (P : PrincipalFactors c)
    (h : R.MarkedWindows A P.placement.map) :
    let F := A.family H P
    ∀ X ∈ [F.emission.map, F.occupied.map, F.clockRotation.map, F.binding.map],
      let Y : Unitary completedHilbert completedHilbert :=
        (F.placement.map.symm.trans X).trans F.placement.map
      R.Confined (unitaryOp Y - 1) ∧ R.Confined (unitaryOp Y.symm - 1) := by
  obtain ⟨K, hK, hf, ha, ho, hl, hs, ht⟩ := h
  intro F X hX
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hX
  rcases hX with rfl | rfl | rfl | rfl
  · exact confined_completion hr (QG.Scalar.Microscopic.RadialEmissionBank.completion A.bank) P.placement.map
      (R.emission_series A.bank P.placement.map hK A.onDyad (hs 0) (ht 0))
      (R.chain_series A.bank.source P.placement.map Prod.fst hK (fun d z => hs d z.1 z.2))
      (R.chain_series (physicalLevels A.sources true) P.placement.map id hK ht)
  · let D := markedMoving O
    let Q (V : Unitary completedHilbert completedHilbert) : Prop :=
      let Y : Unitary completedHilbert completedHilbert :=
        (P.placement.map.symm.trans V).trans P.placement.map
      R.Confined (unitaryOp Y - 1) ∧ R.Confined (unitaryOp Y.symm - 1)
    change Q O.occupied.map
    have hMap : (show Unitary completedHilbert completedHilbert from O.occupied.map) =
        QG.Scalar.Binding.MovingCompletion.unitary D := rfl
    exact (congrArg Q hMap).mpr (confined_moving hr D P.placement.map hK ho hl)
  · exact confined_enclosures hr (Enclosures.marked_clock R A P P.placement.map hK (hl 0) (ht 0))
  · exact confined_completion hr (QG.Scalar.Binding.BindingChainAssembly.completionData T.chains) P.placement.map
      (R.binding_series T.chains P.placement.map bindingIndex hK (hf 0) (ha 0))
      (R.chain_series T.chains.first P.placement.map bindingIndex hK hf)
      (R.chain_series T.chains.assigned P.placement.map (fun z => bindingIndex z.1) hK
        (fun d z => ha d z.1 z.2))

end QG.Scalar.Dynamics.Radiation.ShiftRows
