import QG.Scalar.BlackHoles.Records.Outgoing.PrepinWait
import QG.Scalar.BlackHoles.Binding.Receipts.ReceiptEvolutionGraph
import QG.Scalar.BlackHoles.Records.OpticalTransport.ReachedFlightMovingRows

/-! Ordinary unitary comparison on the reached pre-pin interval. -/

noncomputable section

open Set MeasureTheory
open scoped Classical Interval NNReal

namespace QG.Scalar.Records

open ScalarModel ScalarModel.Null ScalarModel.BH ScalarModel.BH.Driven ScalarModel.RecordTape Recognition Witness
open QG.Canonical.AppliedControls QG.Canonical.BH.Driven QG.Canonical.RelayBank
open QG.Scalar.Scattering BoundedInteraction StrongVolterra
open QG.Scalar.Binding.ReceiptEvolutionGraph (evolution evolution_difference evolution_initial
  evolution_source_continuous)
open QG.Scalar.Integration (apparatus_free_add apparatus_free_zero)
open private rotating rotating_deriv diagonal_correction_deriv
  from QG.Scalar.BlackHoles.Binding.Receipts.ReceiptEvolutionGraph
open private interaction_apply from QG.Scalar.BlackHoles.Binding.Receipts.ReceiptBoundedEvolution

variable {c : Constants} {x : Realized c} {w : ScalarModel.Field x} {j : ℝ}
variable {F : Barrier} {f : Factors x} {B : QG.Canonical.BH.System w f j F}
variable {i : Bool} {R : ℝ} {b : Radius} {d : Mesh} {p : Body.Calibration b}
variable {M : Body.Assignment f p} {A : QG.Canonical.BH.Occupation B} {h : R ≥ A.first}
variable {ε C δ : ℝ} {Q : Plan M A i h d ε C δ} {r : Q.Settings}
variable {E : Base x d R}

private theorem prepinKitFree_continuous (Y : Engine E) (v : E.kit.H.E) :
    Continuous fun s : ℝ => E.kit.free (c.length * s) v := by
  let J := pairWith Y.parts Y.dial.state
  have hc := QG.Spectral.continuousBoundedOrbit Y.base (Y.parts.pair v Y.dial.state)
    (c := 1) (by unfold Function.uncurry forward; fun_prop) zero_le_one
    (fun s e => (forwardNorm 1 s e).le)
  convert J.adjoint.continuous.comp hc using 1
  funext s
  rw [Function.comp_apply, Y.sum]
  change _ = (pairWith Y.parts Y.dial.state).adjoint
    (Y.parts.pair (E.kit.free (c.length * s) v) Y.dial.state)
  rw [pairWith_adjoint, inner_self_eq_norm_sq_to_K, Y.dial.initial.1]
  norm_num

private def prepinKitGroup (Y : Engine E) : BoundedInteraction.Group E.kit.H where
  U s := E.kit.free (c.length * s)
  add s t v := by
    rw [apparatus_free_add, mul_add]
  continuous := prepinKitFree_continuous Y

private theorem prepinSchedule_bounded (Y : Engine E) :
    ∃ K : ℝ≥0, ∀ q, ‖Y.schedule q‖ ≤ K := by
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn Y.positive.2.1.continuousOn
    (s := Icc (loadTime R) Y.stop)
  refine ⟨K.toNNReal, fun q => ?_⟩
  by_cases hq : q ∈ Icc (loadTime R) Y.stop
  · exact (hK q hq).trans (Real.le_coe_toNNReal _)
  · have hz : Y.schedule q = 0 :=
      Function.notMem_support.mp (fun h => hq (Y.positive.2.2 (subset_tsupport _ h)))
    rw [hz, norm_zero]
    exact NNReal.coe_nonneg _

private def prepinScheduleCoefficient (Y : Engine E) : Coefficient E.kit.H where
  op := Y.schedule
  bound := (prepinSchedule_bounded Y).choose
  norm_le := (prepinSchedule_bounded Y).choose_spec
  continuous _ := Y.positive.2.1.clm_apply continuous_const

private theorem prepinSchedule_selfAdjoint (Y : Engine E) (q : ℝ) :
    IsSelfAdjoint (prepinScheduleCoefficient Y |>.op q) :=
  (ContinuousLinearMap.nonneg_iff_isPositive.mp (Y.positive.1 q)).isSelfAdjoint

private theorem prepinMinusI_re : (-Complex.I).re = 0 := by simp

/-- The ordinary propagator of the installed schedule, using the exact
laboratory free group in clock-length units and the negative Schrödinger sign. -/
def prepinOrdinary (Y : Engine E) (a q : ℝ) : Unitary E.kit.H E.kit.H :=
  evolution (prepinKitGroup Y) (-Complex.I) prepinMinusI_re (prepinScheduleCoefficient Y)
    (prepinSchedule_selfAdjoint Y) a q

private def prepinZeroCoefficient : Coefficient E.kit.H where
  op _ := 0
  bound := 0
  norm_le _ := by simp
  continuous _ := continuous_const

private theorem prepinZero_selfAdjoint (q : ℝ) :
    IsSelfAdjoint ((prepinZeroCoefficient (E := E)).op q) := IsSelfAdjoint.zero _

private theorem prepinZero_evolution (Y : Engine E) (a q : ℝ) (v : E.kit.H.E) :
    evolution (prepinKitGroup Y) (-Complex.I) prepinMinusI_re prepinZeroCoefficient
      prepinZero_selfAdjoint a q v = E.kit.free (c.length * (q - a)) v := by
  let G := prepinKitGroup Y
  let U := rotating G (-Complex.I) prepinMinusI_re prepinZeroCoefficient prepinZero_selfAdjoint a
  have hD (t : ℝ) : HasDerivAt (fun s => U s v) 0 t := by
    have hd := rotating_deriv G (-Complex.I) prepinMinusI_re prepinZeroCoefficient
      prepinZero_selfAdjoint a t v
    simpa only [U, interaction_apply, prepinZeroCoefficient, zero_apply, smul_zero, map_zero] using hd
  have hconst := is_const_of_deriv_eq_zero (fun t => (hD t).differentiableAt)
    (fun t => (hD t).deriv) q a
  have ha : U a v = G.U (-a) v := by
    have ht := evolution_initial G (-Complex.I) prepinMinusI_re prepinZeroCoefficient
      prepinZero_selfAdjoint a v
    apply (G.U a).injective
    rw [G.add, add_neg_cancel, G.zero]
    exact ht
  change G.U q (U q v) = _
  rw [hconst, ha, G.add]
  rfl

/-- The forward comparison to the bare orbit charges only the schedule
acting on the bare column, in the exact laboratory norm. -/
theorem prepinOrdinary_compare_free (Y : Engine E) {a q : ℝ} (haq : a ≤ q)
    (v : E.kit.H.E) :
    ‖prepinOrdinary Y a q v - E.kit.free (c.length * (q - a)) v‖ ≤
      ∫ s in a..q, ‖Y.schedule s (E.kit.free (c.length * (s - a)) v)‖ := by
  let Y₁ := prepinOrdinary Y
  have he := evolution_difference (prepinKitGroup Y) (-Complex.I) prepinMinusI_re
    (prepinScheduleCoefficient Y) (prepinSchedule_selfAdjoint Y) prepinZeroCoefficient
    prepinZero_selfAdjoint a q v
  change _ - Y₁ a q v = (-Complex.I) • ∫ s in a..q,
    Y₁ s q ((0 - Y.schedule s) (evolution (prepinKitGroup Y) (-Complex.I) prepinMinusI_re
      prepinZeroCoefficient prepinZero_selfAdjoint a s v)) at he
  simp only [prepinZero_evolution, zero_sub] at he
  change E.kit.free (c.length * (q - a)) v - Y₁ a q v = (-Complex.I) •
    ∫ s in a..q, Y₁ s q ((-Y.schedule s) (E.kit.free (c.length * (s - a)) v)) at he
  rw [norm_sub_rev, he, norm_smul, norm_neg, Complex.norm_I, one_mul]
  refine (intervalIntegral.norm_integral_le_integral_norm haq).trans_eq ?_
  apply intervalIntegral.integral_congr
  intro s _
  simp only [LinearIsometryEquiv.norm_map, neg_apply, norm_neg]

/-- Ordinary comparison for the old/body product exiting the actual receipt.
The compact pulse endpoints belong to this estimate. -/
theorem prepinReceipt_ordinary_wait (V : Run Q r) (hR : 1 ≤ R) {test q : ℝ}
    (chron : RelayBankChronology Q.route Q.bank test)
    (hg : V.commands.guides.last ≤ q) (hq : q ≤ loadTime R + 2) (ρ : ℝ)
    (u : (Dits Q.load.old).E) (v : (Dits Q.load.rem).E) :
    let a := V.commands.guides.last
    let ψ := oldReceiptOrbit V ρ (Q.load.split.pair u v) a
    ‖prepinOrdinary V.engine a q ψ - Q.base.kit.free (c.length * (q - a)) ψ‖ ≤
      (q - a) * (C * (loan d.ζ R) ^ (-3 / 2 : ℝ)) * (‖u‖ * ‖v‖) := by
  intro a ψ
  let B := C * (loan d.ζ R) ^ (-3 / 2 : ℝ) * (‖u‖ * ‖v‖)
  refine (prepinOrdinary_compare_free V.engine hg ψ).trans ?_
  have hc : Continuous (fun s : ℝ => ‖V.engine.schedule s
      (Q.base.kit.free (c.length * (s - a)) ψ)‖) :=
    (V.engine.positive.2.1.clm_apply
      ((prepinKitFree_continuous V.engine ψ).comp (continuous_id.sub continuous_const))).norm
  calc
    _ ≤ ∫ _ in a..q, B := intervalIntegral.integral_mono_on hg (hc.intervalIntegrable _ _)
      intervalIntegrable_const fun s hs => (prepinReceipt_schedule V hR chron hs.1
        (hs.2.trans hq) ρ u v).2
    _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul]; dsimp only [B]; ring

/-- At any start date, a bare graph column has the exact instantaneous
ordinary derivative, with its installed bounded schedule image added. -/
theorem prepinOrdinary_hasDerivAt (Y : Engine E) (a : ℝ)
    {v bare : E.kit.H.E}
    (hb : HasDerivAt (fun s : ℝ => E.kit.free (c.length * s) v) (-Complex.I • bare) 0) :
    HasDerivAt (fun s : ℝ => prepinOrdinary Y a (a + s) v)
      (-Complex.I • (bare + Y.schedule a v)) 0 := by
  have hd := diagonal_correction_deriv (prepinKitGroup Y) (-Complex.I) prepinMinusI_re
    (prepinScheduleCoefficient Y) (prepinSchedule_selfAdjoint Y) a v
  change HasDerivAt (fun s => prepinOrdinary Y a (a + s) v - E.kit.free (c.length * s) v)
    (-Complex.I • Y.schedule a v) 0 at hd
  have hsum := hb.add hd
  rw [← smul_add] at hsum
  convert hsum using 1
  funext s
  simp only [Pi.add_apply]
  abel

/-- At the receiver entry the ordinary generator is the bare field,
stock and rotor image plus the installed loan correction on that same
unarmed product. The optical sandwich kills the product exactly. -/
theorem prepinReceiver_ordinaryGraph (V : Run Q r) (hR : 1 ≤ R)
    {test : ℝ} (chron : RelayBankChronology Q.route Q.bank test)
    {field field' : x.H.E} {stock stock' : V.commands.portBank.spectators.E}
    (rotor : Q.base.frame.body.E) {rotor' : Q.base.kit.H.E}
    (hf : Graph (housingMassSpectrum x).operator field field')
    (hs : Graph V.commands.portBank.spectatorCharge.operator stock stock')
    (hy : HasDerivAt (fun s : ℝ => placedRotorWait Q.base s
      (placed Q.base field (V.commands.portBank.sector false true 0 stock) rotor))
      (-Complex.I • rotor') 0) :
    let a := loadTime R + 2
    let P := V.commands.portBank.sector false true 0
    let ψ := placed Q.base field (P stock) rotor
    let bare := placed Q.base field' (P stock) rotor +
      placed Q.base field ((loan d.ζ R) • P stock + P stock') rotor + rotor'
    HasDerivAt (fun s : ℝ => prepinOrdinary V.engine a (a + s) ψ)
      (-Complex.I • (bare + V.commands.loanPart a ψ)) 0 := by
  intro a P ψ bare
  have ho : V.commands.opticalPart a ψ = 0 := by
    have hz := prepinOptical_free_zero V a 0 field stock rotor
    rwa [mul_zero, apparatus_free_zero] at hz
  have he : V.engine.schedule a ψ = V.commands.loanPart a ψ := by
    rw [prepinSchedule_eq_corrections V hR chron V.commands.begin.2 le_rfl,
      add_apply, ho, add_zero]
  rw [← he]
  exact prepinOrdinary_hasDerivAt V.engine a (prepinReceiver_bareGraph V rotor hf hs hy)

/-- The same bare image enters the mounted engine graph for an arbitrary
dial vector in the original split. -/
theorem prepinReceiver_mountedBareGraph (V : Run Q r)
    {field field' : x.H.E} {stock stock' : V.commands.portBank.spectators.E}
    (rotor : Q.base.frame.body.E) {rotor' : Q.base.kit.H.E}
    (hf : Graph (housingMassSpectrum x).operator field field')
    (hs : Graph V.commands.portBank.spectatorCharge.operator stock stock')
    (hy : HasDerivAt (fun s : ℝ => placedRotorWait Q.base s
      (placed Q.base field (V.commands.portBank.sector false true 0 stock) rotor))
      (-Complex.I • rotor') 0) (dial : V.engine.dial.H.E) :
    let P := V.commands.portBank.sector false true 0
    let ψ := placed Q.base field (P stock) rotor
    let bare := placed Q.base field' (P stock) rotor +
      placed Q.base field ((loan d.ζ R) • P stock + P stock') rotor + rotor'
    Graph V.engine.base.operator (V.engine.parts.pair ψ dial) (V.engine.parts.pair bare dial) := by
  intro P ψ bare
  apply (spectral_forward_hasDerivAt_zero_iff _ _ _).mp
  simp_rw [V.engine.sum]
  let L := pairWith V.engine.parts dial
  have hd := (L.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0
    (prepinReceiver_bareGraph V rotor hf hs hy)
  change HasDerivAt (fun s : ℝ => L (Q.base.kit.free (c.length * s) ψ))
    (L (-Complex.I • bare)) 0 at hd
  rw [map_smul] at hd
  exact hd

end QG.Scalar.Records
