import QG.Scalar.BlackHoles.Records.Outgoing.PrepinReceiverEntry
import QG.Scalar.BlackHoles.Records.OpticalTransport.FlightReachedReceiverFreeBulk
import QG.Scalar.BlackHoles.Records.OpticalTransport.RelayChronology
import QG.Scalar.BlackHoles.Records.OpticalTransport.PlacedArmingCommutation
import QG.Boson.Vacuum

/-! The literal wait after the old receipt, with the original field,
registers, stock, and apparatus on the unarmed receiver column. -/

noncomputable section

open Set MeasureTheory
open scoped Classical

namespace QG.Scalar.Records

open ScalarModel ScalarModel.Null ScalarModel.BH ScalarModel.BH.Driven ScalarModel.RecordTape Recognition Witness
open QG.Canonical.AppliedControls QG.Canonical.BH.Driven QG.Canonical.RelayBank
open QG.Canonical.BodyLaunch QG.Canonical.OldExchange

open private placedSplit from QG.Scalar.BlackHoles.Records.Outgoing.InstalledPinControl
open private kit_free_factor forward_zero_apply from QG.Scalar.BlackHoles.Records.Histories.LoadedEntranceGraph
open private pair_hasDerivAt from QG.Scalar.BlackHoles.Records.Histories.PoweredBlankEntrance

variable {c : Constants} {x : Realized c} {w : ScalarModel.Field x} {j : ℝ}
variable {F : Barrier} {f : Factors x} {B : QG.Canonical.BH.System w f j F}
variable {i : Bool} {R : ℝ} {b : Radius} {d : Mesh} {p : Body.Calibration b}
variable {M : Body.Assignment f p} {A : QG.Canonical.BH.Occupation B} {h : R ≥ A.first}
variable {ε C δ : ℝ} {Q : Plan M A i h d ε C δ} {r : Q.Settings}

private theorem prepinStockPrice : stockPrice Q.timing true 0 = loan d.ζ R := by
  simp [stockPrice]

private theorem prepinCarrierPrice (ι : Type) :
    (((prepinReceiverLabel Q ι).val.receiverWord (fun _ _ => 0)).carrierPrice) = 0 := by
  have hw : (prepinReceiverLabel Q ι).val.receiverWord (fun _ _ => 0) = fun _ _ => 0 := by
    funext u m
    simp [ReachedPacketLabel.receiverWord, prepinReceiverLabel]
  rw [hw]
  let empty : FlightReceiverGuideWord Q.timing := fun _ _ => 0
  have hdeg : empty.counts.totalDegree = 0 := by
    simp [FlightGuideWord.totalDegree, empty]
  let : IsEmpty (Fin empty.counts.totalDegree) := ⟨fun j => by
    have hj := j.isLt
    omega⟩
  change empty.carrierPrice = 0
  exact Finset.sum_of_isEmpty _

/-- The reached blank receiver has no fresh carrier phase. Its only
stock phase is the original loan-up phase, and all other factors retime. -/
theorem prepinReceiver_free (V : Run Q r) (hR : 0 < R)
    (hgap : 1 < guideWidth d R * gap d R) (ι : Type)
    (old : V.oldReceipt.guides.old.E) (rest : V.pulses.joint.registers.rest.E)
    (dates : Q.timing.Port → ℝ) (s : ℝ) (v : x.H.E) (y : Q.base.frame.body.E) :
    let J := V.pulses.joint.registers
    let z := (prepinReceiverLabel Q ι).val
    Q.base.kit.free (c.length * s) (placed Q.base v (V.commands.portBank.sector false true 0
      (reachedReceiverSpectator (J := J) (hR := hR)
        V.oldReceipt.guides hgap (fun _ _ => 0) old rest dates z)) y) =
    forward 1 s (loan d.ζ R) • placedRotorWait Q.base s
      (placed Q.base (x.wait (c.length * s) v) (V.commands.portBank.sector false true 0
        (reachedReceiverSpectator (J := J) (hR := hR)
          V.oldReceipt.guides hgap (fun _ _ => 0)
          (V.oldReceipt.guides.oldFock.price.bounded (forward 1 s) old)
          (J.restCharge.bounded (forward 1 s) rest) (fun u => dates u + s) z)) y) := by
  dsimp only
  have hf := reachedReceiverPlaced_free (J := V.pulses.joint.registers) (hR := hR)
    Q.bank.pose V.oldReceipt.guides hgap (fun _ _ => 0) old rest dates
    (prepinReceiverLabel Q ι).val s false true v y
  rw [prepinCarrierPrice, add_zero] at hf
  simpa only [prepinReceiverLabel, prepinStockPrice] using hf

/-- The comparison at the end of the receipt has the actual unarmed
stock and the original prepared rotor. -/
theorem prepinReceipt_last (V : Run Q r) (ρ : ℝ)
    (u : (Dits Q.load.old).E) (v : (Dits Q.load.rem).E) :
    let a := V.commands.guides.last
    oldReceiptOrbit V ρ (Q.load.split.pair u v) a =
      placed Q.base (x.J (Q.load.frame.divide.pair V.oldReceipt.empty
        (V.commands.row.bodyAt a ρ v)))
        (V.commands.portBank.sector false true 0 (V.oldStock (a - ρ) u))
        Q.base.frame.initial := by
  dsimp only
  rw [oldReceiptOrbit_last, V.oldReceipt.afterAction, V.oldStockAction]
  rfl

/-- The bare wait from the actual receipt endpoint. The old memory is
at the physical date q - ρ, while the rest and rotor have their genuine
evolution and the loan retains its scalar phase. -/
theorem prepinReceipt_free (V : Run Q r) (q ρ : ℝ)
    (u : (Dits Q.load.old).E) (v : (Dits Q.load.rem).E) :
    let J := V.pulses.joint.registers
    let a := V.commands.guides.last
    let s := q - a
    let field := x.J (Q.load.frame.divide.pair V.oldReceipt.empty
      (V.commands.row.bodyAt a ρ v))
    Q.base.kit.free (c.length * s) (oldReceiptOrbit V ρ (Q.load.split.pair u v) a) =
      forward 1 s (loan d.ζ R) • placedRotorWait Q.base s
        (placed Q.base (x.wait (c.length * s) field) (V.commands.portBank.sector false true 0
          (J.slots.V 0 (J.split.pair (V.oldReceipt.memory (q - ρ) (V.inverse.oldInput u))
            (J.restCharge.bounded (forward 1 s) J.aux)))) Q.base.frame.initial) := by
  intro J a s field
  rw [prepinReceipt_last, kit_free_factor]
  let : IsProbabilityMeasure Q.base.frame.μ := Q.base.frame.uniform.1
  have hp : ∀ᵐ z ∂(volume.prod Q.base.frame.μ), ∀ v,
      poseOp x z (Q.bank.pose.rotation z.2) (x.wait (c.length * s) v) =
        x.wait (c.length * s) (poseOp x z (Q.bank.pose.rotation z.2) v) := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae Q.bank.pose.rotations] with z hz
    exact pose_wait_commutes z (Q.bank.pose.rotation z.2) hz (c.length * s)
  rw [placed, placed_fieldStock_pair Q.bank.pose _ _ hp]
  change placedRotorWait Q.base s (placed Q.base (x.wait (c.length * s) field)
    (Q.base.charges.bounded (forward 1 s) (V.commands.portBank.sector false true 0
      (J.slots.V 0 (J.split.pair (V.oldReceipt.memory (a - ρ) (V.inverse.oldInput u)) J.aux))))
    Q.base.frame.initial) = _
  rw [J.freeSector, V.oldReceipt.free, prepinStockPrice,
    show a - ρ + s = q - ρ by dsimp only [s]; ring]
  change placedRotorWait Q.base s ((pairWith (swapLegs (placedSplit Q.base))
    (x.wait (c.length * s) field)) (pairWith Q.base.extras Q.base.frame.initial
      (forward 1 s (loan d.ζ R) • _))) = _
  rw [map_smul, map_smul, map_smul]
  rfl

private theorem prepinPulse_zero_before {H : Hilbert} (g : Pulse H) {q : ℝ}
    (hq : q ≤ g.first) : g.op q = 0 := by
  have hz : g.shape q = 0 := by
    by_contra hn
    exact (not_lt_of_ge hq) (g.envelope.2.2.2 (subset_tsupport _ hn)).1
  rw [Pulse.op, hz, zero_smul]

private theorem prepinPulse_zero_after {H : Hilbert} (g : Pulse H) {q : ℝ}
    (hq : g.last ≤ q) : g.op q = 0 := by
  have hz : g.shape q = 0 := by
    by_contra hn
    exact (not_lt_of_ge hq) (g.envelope.2.2.2 (subset_tsupport _ hn)).2
  rw [Pulse.op, hz, zero_smul]

/-- Every literal pulse in the installed schedule is off through the
closed wait. The two continuous corrections are retained in this identity. -/
theorem prepinSchedule_eq_corrections (V : Run Q r) (hR : 1 ≤ R)
    {test q : ℝ} (chron : RelayBankChronology Q.route Q.bank test)
    (hg : V.commands.guides.last ≤ q) (hq : q ≤ loadTime R + 2) :
    V.engine.schedule q = V.commands.loanPart q + V.commands.opticalPart q := by
  let I := V.commands
  have hmove : I.move.last ≤ q := by
    rw [I.row.last]
    have hr := Real.rpow_le_one_of_one_le_of_nonpos hR (by norm_num : (-7/8 : ℝ) ≤ 0)
    linarith [I.begin.1, I.guides.inside]
  have harm : q ≤ I.arm.first := hq.trans I.armingWindow.1.1
  have hreset : q ≤ I.reset.first := harm.trans (I.arm.inside.le.trans I.armingWindow.2)
  have hrelay : 0 < relays d R := by
    apply Nat.ceil_pos.mpr
    have hp : 0 < R := zero_lt_one.trans_le hR
    have hlog := Real.log_nonneg hR
    unfold Lw
    positivity
  let first : Fin (relays d R) := ⟨0, hrelay⟩
  have hs (u : Q.timing.Port) :
      (I.mix u).op q + (I.emit u).op q + (I.launch u).op q + (I.read u).op q +
        ∑ k, (I.chain u k).op q = 0 := by
    obtain ⟨hm, he, hc, _, _, _⟩ := I.timing u
    have hstart : q ≤ contactStart Q.timing u :=
      hq.trans ((by linarith : loadTime R + 2 ≤ loadTime R + 3).trans
        (arming_end_le_contactStart Q.timing (zero_lt_one.trans_le hR) u))
    have hmix : q ≤ (I.mix u).first := hstart.trans hm.1
    have hemit : q ≤ (I.emit u).first := hmix.trans ((I.mix u).inside.le.trans hm.2)
    have hdate : q ≤ Q.timing.date u := hemit.trans (he ▸ (I.emit u).inside.le)
    have hchain (k : Fin (relays d R)) : q ≤ (I.chain u k).first := hdate.trans (hc k).1
    have hlaunch : q ≤ (I.launch u).first := by
      have hb := chron.beforeLaunch u first
      rw [← V.fixedFlight.1, ← V.fixedFlight.2.1] at hb
      exact (hchain first).trans ((I.chain u first).inside.le.trans hb)
    have hread : q ≤ (I.read u).first := by
      have hb := chron.afterLaunch u
      rw [← V.fixedFlight.2.1, ← V.fixedFlight.2.2] at hb
      exact hlaunch.trans ((I.launch u).inside.le.trans hb)
    simp only [prepinPulse_zero_before _ hmix, prepinPulse_zero_before _ hemit,
      prepinPulse_zero_before _ hlaunch, prepinPulse_zero_before _ hread,
      fun k => prepinPulse_zero_before (I.chain u k) (hchain k), Finset.sum_const_zero, add_zero]
  rw [I.commands q]
  change I.move.op q + I.guides.op q + I.arm.op q + I.reset.op q + I.correction q + _ = _
  have hguides : I.guides.op q = 0 := prepinPulse_zero_after _ hg
  simp only [prepinPulse_zero_after _ hmove, hguides,
    prepinPulse_zero_before _ harm, prepinPulse_zero_before _ hreset, hs,
    Finset.sum_const_zero, zero_add, add_zero, I.correctionParts]
  rfl

/-- Optical control vanishes on the freely evolved unarmed product.
This uses the actual arm projection and the full laboratory free group. -/
theorem prepinOptical_free_zero (V : Run Q r) (q s : ℝ)
    (field : x.H.E) (stock : V.commands.portBank.spectators.E) (rotor : Q.base.frame.body.E) :
    V.commands.opticalPart q (Q.base.kit.free (c.length * s)
      (placed Q.base field (V.commands.portBank.sector false true 0 stock) rotor)) = 0 := by
  let v := placed Q.base field (V.commands.portBank.sector false true 0 stock) rotor
  have hinit : V.commands.armed v = 0 := V.commands.armedProjection.2 false true 0 field stock rotor
  have hc : Commute V.commands.armed (unitaryOp (Q.base.kit.free (c.length * s))) := by
    rw [installedArmed_eq_canonical V]
    exact canonicalArmingOperator_commute_kit_free _ Q.bank.pose s
  have he := DFunLike.congr_fun hc.eq v
  change V.commands.armed (Q.base.kit.free (c.length * s) v) =
    Q.base.kit.free (c.length * s) (V.commands.armed v) at he
  rw [hinit, map_zero] at he
  change V.commands.opticalPart q (Q.base.kit.free (c.length * s) v) = 0
  conv_lhs => rw [(V.commands.opticalControl q).2.1]
  simp only [mul_apply_eq_comp, he, map_zero]

/-- The defect of the exact bare wait is just the installed loan
correction on the actual column, uniformly in the offset and body input. -/
theorem prepinReceipt_schedule (V : Run Q r) (hR : 1 ≤ R) {test q : ℝ}
    (chron : RelayBankChronology Q.route Q.bank test)
    (hg : V.commands.guides.last ≤ q) (hq : q ≤ loadTime R + 2) (ρ : ℝ)
    (u : (Dits Q.load.old).E) (v : (Dits Q.load.rem).E) :
    let a := V.commands.guides.last
    let ψ := Q.base.kit.free (c.length * (q - a)) (oldReceiptOrbit V ρ (Q.load.split.pair u v) a)
    V.engine.schedule q ψ = V.commands.loanPart q ψ ∧
      ‖V.engine.schedule q ψ‖ ≤ C * (loan d.ζ R) ^ (-3 / 2 : ℝ) * (‖u‖ * ‖v‖) := by
  dsimp only
  let a := V.commands.guides.last
  let ψ := Q.base.kit.free (c.length * (q - a)) (oldReceiptOrbit V ρ (Q.load.split.pair u v) a)
  have ho : V.commands.opticalPart q ψ = 0 := by
    dsimp only [ψ, a]
    rw [prepinReceipt_last]
    exact prepinOptical_free_zero V q _ _ _ _
  have he : V.engine.schedule q ψ = V.commands.loanPart q ψ := by
    rw [prepinSchedule_eq_corrections V hR chron hg hq, add_apply, ho, add_zero]
  refine ⟨he, ?_⟩
  obtain ⟨scale, _, hpin, _⟩ := V.commands.installedPin
  have hn : ‖ψ‖ = ‖u‖ * ‖v‖ := by
    dsimp only [ψ, a]
    rw [LinearIsometryEquiv.norm_map, oldReceiptOrbit_last, LinearIsometry.norm_map, pairNorm]
  rw [he, ← hn]
  exact ((V.commands.loanPart q).le_opNorm ψ).trans
    (mul_le_mul_of_nonneg_right (hpin q).2.2 (norm_nonneg _))

/-- The literal blank receiver's occupied housing field has an original
mass graph at every coherent body coefficient. The tuned resonance gives
the same δ residual with the physical pin subtracted. -/
theorem prepinGridField_bareGraph (Q : Plan M A i h d ε C δ) (v : (Level d R Q.start).E) :
    let field := x.J (Q.level.V Q.start v x.o)
    ∃ e, ‖e‖ ≤ δ * ‖v‖ ∧ Graph (housingMassSpectrum x).operator field
      (raised d R Q.start • field + e - Q.level.correction field) := by
  let H := Q.housing
  let k : Fin (Q.start + 1) := ⟨Q.start, Nat.lt_succ_self _⟩
  have hzero : Q.level.V Q.start v 0 = 0 := by
    have he := H.identified k v 0
    have hz : H.split.pair (H.level k v) 0 = 0 := (pairWith (swapLegs H.split) (H.level k v)).map_zero
    rw [hz, map_zero, map_zero] at he
    exact he.symm
  have hv : Graph x.F.energy.operator x.o (0 : x.H.E) := by
    rw [show x.o = x.F.o from x.Q.vacuum]
    exact QG.Boson.vacuum_energy x.F
  obtain ⟨image, hgraph, hn⟩ := Q.level.adjusted Q.start le_rfl v x.o 0
    (housingSoft_vacuum_mem x R d.ζ) (by simpa only [smul_zero] using hv)
  let field := x.J (Q.level.V Q.start v x.o)
  let price := raised d R Q.start
  have ho : ‖x.o‖ = 1 := by
    rw [show x.o = x.F.o from x.Q.vacuum]
    have he := congrArg Complex.re (QG.Boson.vacuum_unit x.F)
    rw [← RCLike.re_to_complex, inner_self_eq_norm_sq, Complex.one_re] at he
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (he.trans (one_pow 2).symm)
  have he : ‖image - price • field‖ ≤ δ * ‖v‖ := by
    simpa only [hzero, add_zero, ← Complex.coe_smul, map_smul, field, price, ho, mul_one] using hn
  refine ⟨image - price • field, he, (housingMassSpectrum_graph x _ _).mpr ?_⟩
  rw [add_comm (price • field), sub_add_cancel]
  exact (Q.level.tune.2.2 _ _).mp hgraph

/-- The registered old-stock graph is supplied by the guide and rest
graphs in the same digit-zero sector, with no hidden stock charge. -/
theorem prepinOldStock_graph (V : Run Q r) (q : ℝ) (u : (Dits Q.load.old).E)
    {g' : V.line.guides.E} {r' : V.pulses.joint.registers.rest.E}
    (hg : Graph V.line.charge.operator (V.oldReceipt.memory q (V.inverse.oldInput u)) g')
    (hr : Graph V.pulses.joint.registers.restCharge.operator V.pulses.joint.registers.aux r') :
    let J := V.pulses.joint.registers
    let g := V.oldReceipt.memory q (V.inverse.oldInput u)
    Graph V.commands.portBank.spectatorCharge.operator (V.oldStock q u)
      (J.slots.V 0 (J.split.pair g' J.aux + J.split.pair g r')) := by
  intro J g
  apply (spectral_forward_hasDerivAt_zero_iff _ _ _).mp
  change HasDerivAt (fun s : ℝ => V.commands.portBank.spectatorCharge.bounded (forward 1 s)
    (J.slots.V 0 (J.split.pair g J.aux)))
    (-Complex.I • J.slots.V 0 (J.split.pair g' J.aux + J.split.pair g r')) 0
  simp_rw [J.freeSlots _ false true 0]
  have hp := pair_hasDerivAt J.split
    ((spectral_forward_hasDerivAt_zero_iff _ _ _).mpr hg)
    ((spectral_forward_hasDerivAt_zero_iff _ _ _).mpr hr)
  simp only [forward_zero_apply] at hp
  let F := J.slots.V 0
  have hF := (F.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 hp
  change HasDerivAt (fun s : ℝ =>
    F (J.split.pair (V.line.charge.bounded (forward 1 s) g)
      (J.restCharge.bounded (forward 1 s) J.aux)))
    (F (J.split.pair g (-Complex.I • r') + J.split.pair (-Complex.I • g') J.aux)) 0 at hF
  rw [show J.split.pair (-Complex.I • g') J.aux = -Complex.I • J.split.pair g' J.aux
    from (pairWith J.split J.aux).map_smul _ _,
    show J.split.pair g (-Complex.I • r') = -Complex.I • J.split.pair g r'
    from (pairWith (swapLegs J.split) g).map_smul _ _, ← smul_add, map_smul,
    add_comm (J.split.pair g r')] at hF
  exact hF

/-- The bare entrance image adds the physical field mass, the
zero-stock loan charge and all spectator and placed rotor charges. -/
theorem prepinReceiver_bareGraph (V : Run Q r)
    {field field' : x.H.E} {stock stock' : V.commands.portBank.spectators.E}
    (rotor : Q.base.frame.body.E) {rotor' : Q.base.kit.H.E}
    (hf : Graph (housingMassSpectrum x).operator field field')
    (hs : Graph V.commands.portBank.spectatorCharge.operator stock stock')
    (hy : HasDerivAt (fun s : ℝ => placedRotorWait Q.base s
      (placed Q.base field (V.commands.portBank.sector false true 0 stock) rotor))
      (-Complex.I • rotor') 0) :
    let P := V.commands.portBank.sector false true 0
    let ψ := placed Q.base field (P stock) rotor
    let bare := placed Q.base field' (P stock) rotor +
      placed Q.base field ((loan d.ζ R) • P stock + P stock') rotor + rotor'
    HasDerivAt (fun s : ℝ => Q.base.kit.free (c.length * s) ψ) (-Complex.I • bare) 0 := by
  dsimp only
  have hstock := placedFlight_stock_graph V.commands.portBank false true 0 hs
  rw [prepinStockPrice] at hstock
  exact placedFlight_bare_of_graph Q.bank.pose rotor hf hstock hy

end QG.Scalar.Records
