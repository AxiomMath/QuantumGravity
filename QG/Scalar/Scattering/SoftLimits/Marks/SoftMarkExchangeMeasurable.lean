import QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkExchange

/-! Joint measurability of the normalized exchange sample at a fixed scale. -/

noncomputable section
open Filter MeasureTheory Set
namespace QG.Scalar.Scattering
open ScalarModel Fields Canonical.HardShift

open private measurable_shiftIncoming measurable_shiftFour measurable_shiftTotal
  from QG.Scalar.Scattering.Shifts.HardShiftMeasurable

private abbrev ExchangeBase := (Shell 1 × Shell 2) × Space3
private abbrev ExchangeSample := ExchangeBase × Sample

private theorem softMarkExchange_measurable_snoc {Ω : Type*} [MeasurableSpace Ω]
    {f : Ω → Shell 2} {g : Ω → Space3} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun y => (Fin.snoc (f y) (g y) : Shell 3)) := by
  apply measurable_pi_iff.mpr
  intro i
  cases i using Fin.lastCases with
  | last => simpa only [Fin.snoc_last] using hg
  | cast i =>
    simp only [Fin.snoc_castSucc]
    exact (measurable_pi_apply i).comp hf

set_option maxHeartbeats 550000 in
theorem SoftMarkExchange.measurable (A : SoftMarkExchange) (c : Constants) (D : RareGapCut)
    (B : ℝ) (j : ℕ) (a t s d : ℝ) {P : Set (Shell 2)} {F : Set (Sector 2)}
    (hf : SmoothPackets c F P) {u : Sector 2} (hu : u ∈ F)
    {χ : Shell 1 × Shell 2 → ℝ} (hχ : Continuous χ) :
    Measurable (Function.uncurry (A.row c a)) ∧
    Measurable (Function.uncurry (Function.uncurry (A.sample c D B j a t s d u χ))) := by
  let post (y : ExchangeBase) := A.post y.1.2 y.2
  let row (y : ExchangeBase) := A.row c a y.1 y.2
  have hDaughters : Measurable (fun y : Shell 2 × Space3 => fastTreeDaughters y.1 y.2) := by
    simp_rw [← fastTreeChart_symm 1]
    exact (fastTreeChart 1).symm.measurable
  have hPost : Measurable post := (Boson.shell_perm_preserving A.slots).measurable.comp
    (hDaughters.comp (measurable_fst.snd.prodMk measurable_snd))
  have hRow : Measurable row := by
    unfold row SoftMarkExchange.row
    simp only [softShiftShell_apply]
    apply measurable_pi_iff.mpr
    intro i
    fin_cases i
    · change Measurable (fun y : ExchangeBase => a • (c.hbar • post y 0))
      exact (measurable_const_smul a).comp
        ((measurable_const_smul c.hbar).comp ((measurable_pi_apply 0).comp hPost))
    · change Measurable (fun y : ExchangeBase => a • (c.hbar • post y 1))
      exact (measurable_const_smul a).comp
        ((measurable_const_smul c.hbar).comp ((measurable_pi_apply 1).comp hPost))
    · change Measurable (fun y : ExchangeBase => a^6 • (c.hbar • y.1.1 0))
      exact (measurable_const_smul (a^6)).comp
        ((measurable_const_smul c.hbar).comp ((measurable_pi_apply 0).comp measurable_fst.fst))
  refine ⟨hRow, ?_⟩
  let k (y : ExchangeSample) := row y.1
  let v (y : ExchangeSample) := A.source c a y.1.1 y.1.2 y.2
  have hk : Measurable k := hRow.comp measurable_fst
  have hSample : Measurable (fun y : ExchangeSample => (k y, y.2)) := hk.prodMk measurable_snd
  let pIn (y : ExchangeSample) : Shell 2 := c.hbar⁻¹ • (a⁻¹ • incoming c (k y) A.emitter y.2.1 y.2.2)
  have hIncoming : Measurable pIn :=
    (((measurable_shiftIncoming c A.emitter).comp hSample).const_smul a⁻¹).const_smul c.hbar⁻¹
  have hTail : Measurable (fun y : ExchangeSample => post y.1 2) :=
    (measurable_pi_apply (2 : Fin 3)).comp (hPost.comp measurable_fst)
  have hReturn := softMarkExchange_measurable_snoc hIncoming hTail
  have hv : Measurable v := (Boson.shell_perm_preserving A.order).measurable.comp hReturn
  have hGap : Measurable softMarkSplitGap := by unfold softMarkSplitGap; fun_prop
  have hEnergy : Measurable (fun y : ExchangeSample => energy (k y)) :=
    (measurable_shiftTotal.comp hk).fst
  have hShift : Measurable (fun y : ExchangeSample => (shifted c (k y) A.emitter y.2.1).1) :=
    ((measurable_shiftFour c A.emitter).comp (hk.prodMk measurable_snd.fst)).fst
  have hClock : Measurable (fun y : ExchangeSample => (a*d) *
      (a⁻¹ * (energy (k y) - (shifted c (k y) A.emitter y.2.1).1)) / c.hbar) :=
    (measurable_const.mul (measurable_const.mul (hEnergy.sub hShift))).div_const _
  have hParent : Measurable (fun y : ExchangeSample => y.1.1.2 0) :=
    (measurable_pi_apply 0).comp measurable_fst.fst.snd
  have hTransfer : Measurable (fun y : ExchangeSample => y.1.2) := measurable_fst.snd
  have hDaughter := hParent.sub hTransfer
  have hOutgoing : Measurable (fun y : ExchangeSample =>
      a*s * (‖y.1.1.2 0‖ - (‖y.1.2‖ + ‖y.1.1.2 0 - y.1.2‖))) :=
    measurable_const.mul (hParent.norm.sub (hTransfer.norm.add hDaughter.norm))
  have hPhase : Measurable (fun y : ExchangeSample => A.phase c a t s d y.1.1 y.1.2 y.2) :=
    ((measurable_const.mul (hGap.comp hv)).add hClock).add hOutgoing
  have hCis : Measurable cis := by unfold cis; fun_prop
  have hCut : Measurable (fun y : ExchangeSample => (χ y.1.1 : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp (hχ.measurable.comp measurable_fst.fst)
  have hScaled (X : SoftMarkArrow) : Measurable (X.scaled c D j a) :=
    measurable_const.mul ((X.measurable c D j 1).comp (measurable_const_smul a))
  have hSplit : Measurable (fun y : ExchangeSample => A.split.scaled c D j a (v y 0, v y 1)) :=
    (hScaled A.split).comp
      (((measurable_pi_apply 0).comp hv).prodMk ((measurable_pi_apply 1).comp hv))
  have hTurn : Measurable (fun y : ExchangeSample => softMarkTurn A.turn y.1.1.2 y.1.2) := by
    cases A.turn
    · exact hTransfer.prodMk hDaughter
    · exact hDaughter.prodMk (hParent.sub hDaughter)
  have hJoin := (hScaled A.join).comp hTurn
  have hRate : Measurable (fun y : ExchangeSample => softMarkRate c B a (k y) A.emitter A.output A.spin y.2) :=
    measurable_const.mul
      ((measurable_softMarkEntryFactor c B 0 A.emitter A.output A.spin).comp hSample)
  have hIncident : Measurable
      (fun y : ExchangeSample => cartesian c u (fastTreeIncident (v y) ∘ A.pair) A.input) :=
    (softMark_incident_measurable hf hu A.input).comp ((Boson.shell_perm_preserving A.pair).measurable.comp
      ((fastTreeIncident_quasi 1).measurable.comp hv))
  exact (hCis.comp hPhase).mul ((((hCut.mul hSplit).mul hJoin).mul hRate).mul hIncident)

end QG.Scalar.Scattering
