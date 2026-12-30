import QG.Scalar.BlackHoles.Records.OpticalTransport.FreshCountPlacement
import QG.Scalar.BlackHoles.Records.Outgoing.ClockWork
import QG.Spectral.Translations

/-! Exact propagation of an installed guide projection through the autonomous
engine, conditional on the commutation of the paid controls. -/

noncomputable section
open Filter MeasureTheory
open scoped Classical InnerProductSpace ComplexConjugate

namespace QG.Scalar.Records
open ScalarModel ScalarModel.BH ScalarModel.BH.Driven ScalarModel.RecordTape Witness Recognition
open Canonical.BH.Driven
open Canonical.RelayBank

variable {c : Constants} {x : Realized c} {d : Mesh} {R : ℝ} {E : Base x d R}

private theorem cutoff_commutes (Y : Engine E) {P : Op E.kit.H}
    (h : ∀ q, Commute P (Y.schedule q)) (i j : ℕ) (v : E.kit.H.E) :
    P (cutoff Y.schedule Y.dial.T i j v) = cutoff Y.schedule Y.dial.T i j (P v) := by
  let g (q : ℝ) := cis ((modePrice Y.dial.T j - modePrice Y.dial.T i) * q) •
    Y.schedule q v
  have hg : Continuous g := by
    exact (by unfold cis; fun_prop : Continuous fun q : ℝ =>
      cis ((modePrice Y.dial.T j - modePrice Y.dial.T i) * q)).smul
        (Y.positive.2.1.clm_apply continuous_const)
  unfold cutoff
  change (P.restrictScalars ℝ) (_ • _) = _
  rw [map_smul]
  change _ • P (∫ q in _.._, g q) = _
  rw [← P.intervalIntegral_comp_comm (hg.intervalIntegrable _ _)]
  congr 1
  apply intervalIntegral.integral_congr
  intro q _
  change P (cis ((modePrice Y.dial.T j - modePrice Y.dial.T i) * q) • _) = _
  rw [map_smul]
  exact congrArg (fun z => cis ((modePrice Y.dial.T j - modePrice Y.dial.T i) * q) • z)
    (DFunLike.congr_fun (h q).eq v)

private theorem control_commutes (Y : Engine E) {P : Op E.kit.H}
    (hP : IsSelfAdjoint P) (hs : ∀ q, Commute P (Y.schedule q)) :
    Commute (Y.parts.left.pull P) Y.control := by
  let Z := Y.parts.left.pull P
  have hz : Z.adjoint = Z := by
    change (Y.parts.left.pull P).adjoint = _
    rw [← pullAdjoint, hP.adjoint_eq]
  apply onTotal (clock_mode_total Y)
  rintro ⟨v, j⟩
  apply eqByTotal (clock_mode_total Y)
  rintro ⟨u, i⟩
  change ⟪Y.parts.pair u (ket i), Z (Y.control (Y.parts.pair v (ket j)))⟫_ℂ =
    ⟪Y.parts.pair u (ket i), Y.control (Z (Y.parts.pair v (ket j)))⟫_ℂ
  have he := ContinuousLinearMap.adjoint_inner_right Z (Y.parts.pair u (ket i))
    (Y.control (Y.parts.pair v (ket j)))
  rw [hz] at he
  rw [he]
  change ⟪Y.parts.left.pull P (Y.parts.pair u (ket i)), _⟫_ℂ =
    ⟪Y.parts.pair u (ket i), Y.control (Y.parts.left.pull P (Y.parts.pair v (ket j)))⟫_ℂ
  rw [Y.parts.first, Y.parts.first, Y.compressed, Y.compressed, ← cutoff_commutes Y hs]
  exact (ContinuousLinearMap.adjoint_inner_right P _ _).symm.trans
    (by rw [hP.adjoint_eq])

theorem graph_of_forward_commutes {H : Hilbert} (A : Spectrum H) {P : Op H}
    (hP : ∀ q, Commute P (A.bounded (forward 1 q))) {v w : H.E}
    (h : Graph A.operator v w) : Graph A.operator (P v) (P w) := by
  let U (t : ℝ) : Unitary H H :=
    QG.Spectral.unitaryPhase A (waveBB t) (by rw [← waveNeg, ← waveAdd, neg_add_cancel, waveZero])
  have hU (t : ℝ) (z : H.E) : U t z = A.bounded (wave t) z := rfl
  have hs := (stoneOfGroup A hU).2
  apply (hs (P v) (P w)).mp
  have hd := (P.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 ((hs v w).mpr h)
  have hc (t : ℝ) : P (U t v) = U t (P v) := by
    have he := DFunLike.congr_fun (hP (-t)).eq v
    change P (A.bounded (forward 1 (-t)) v) = A.bounded (forward 1 (-t)) (P v) at he
    simpa only [hU, forwardWave, neg_neg, div_one] using he
  change HasDerivAt (fun s => P (U s v)) (P (Complex.I • w)) 0 at hd
  simpa only [map_smul, hc] using hd

private theorem engine_evolution_commutes (Y : Engine E) {P : Op Y.H}
    (hP : ∀ v w, Graph Y.total.operator v w → Graph Y.total.operator (P v) (P w))
    (t : ℝ) : Commute P (unitaryOp (Y.evolution t)) := by
  apply ContinuousLinearMap.ext
  intro z
  change P (Y.evolution t z) = Y.evolution t (P z)
  have hdense : Dense (Y.total.operator.domain : Set Y.H.E) :=
    (Y.total.real id measurable_id).dense_domain
  have he : (fun v => P (Y.evolution t v)) = (fun v => Y.evolution t (P v)) := by
    refine Continuous.ext_on hdense (P.continuous.comp (Y.evolution t).continuous)
      ((Y.evolution t).continuous.comp P.continuous) ?_
    intro v hv
    let w := Y.total.operator ⟨v, hv⟩
    have h : Graph Y.total.operator v w := ⟨hv, rfl⟩
    let f (s : ℝ) := P (Y.evolution s v) - Y.evolution s (P v)
    let g (s : ℝ) := P (Y.evolution s w) - Y.evolution s (P w)
    have hf (s : ℝ) : HasDerivAt f (-Complex.I • g s) s := by
      have hl := (P.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s
        (autonomous_evolution_hasDerivAt Y h s)
      change HasDerivAt (fun r : ℝ => P (Y.evolution r v))
        (P (-Complex.I • Y.evolution s w)) s at hl
      simpa only [f, g, Pi.sub_def, map_smul, smul_sub] using
        hl.sub (autonomous_evolution_hasDerivAt Y (hP v w h) s)
    have hfg (s : ℝ) : Graph Y.total.operator (f s) (g s) :=
      QG.Spectral.graphSub (hP _ _ (poweredGraph Y s h)) (poweredGraph Y s (hP _ _ h))
    have hc (s : ℝ) : HasDerivAt (fun r => ⟪f r, f r⟫_ℂ) 0 s := by
      have hsym := QG.Spectral.symmetricPair (realSymmetric Y.total measurable_id)
        (hfg s) (hfg s)
      convert (hf s).inner ℂ (hf s) using 1
      simp only [inner_smul_right, inner_smul_left, map_neg, Complex.conj_I, neg_neg, hsym]
      ring
    have heq := is_const_of_deriv_eq_zero
      (fun s => (hc s).differentiableAt) (fun s => (hc s).deriv) t 0
    have hf0 : f 0 = 0 := by
      have hstep (a : Y.H.E) : Y.evolution 0 a = a := by
        rw [Y.wait, forwardWave, neg_zero, zero_div, waveZero, boundedOne]
      simp only [f, hstep, sub_self]
    rw [hf0, inner_zero_left] at heq
    exact sub_eq_zero.mp ((inner_self_eq_zero (𝕜 := ℂ)).mp heq)
  exact congrFun he z

/-- A commutant of the bare energy phases and each physical schedule value
survives the installed finite-clock compression and the maximal total graph. -/
theorem engine_evolution_commutes_of_schedule (Y : Engine E) {P : Op E.kit.H}
    (hP : IsSelfAdjoint P)
    (hbase : ∀ t, Commute (Y.parts.left.pull P) (Y.base.bounded (forward 1 t)))
    (hs : ∀ q, Commute P (Y.schedule q)) (t : ℝ) :
    Commute (Y.parts.left.pull P) (unitaryOp (Y.evolution t)) := by
  let Z := Y.parts.left.pull P
  have ht := split_commute Y.parts P (tick Y.dial)
  have hc := control_commutes Y hP hs
  apply engine_evolution_commutes Y
  intro v w hw
  have hb := graph_of_forward_commutes Y.base hbase ((Y.aut v w).mp hw)
  apply (Y.aut _ _).mpr
  have ht' := DFunLike.congr_fun ht.eq v
  have hc' := DFunLike.congr_fun hc.eq v
  change Z (Y.parts.right.pull (tick Y.dial) v) = Y.parts.right.pull (tick Y.dial) (Z v) at ht'
  change Z (Y.control v) = Y.control (Z v) at hc'
  change Graph Y.base.operator (Z v) (Z (w - _ - _)) at hb
  rw [map_sub, map_sub, ht', hc'] at hb
  exact hb

section Installed
variable {w : ScalarModel.Field x} {J : ℝ} {F : Barrier} {f : Factors x}
variable {B : Canonical.BH.System w f J F} {i : Bool} {b : Radius} {p : Body.Calibration b}
variable {M : Body.Assignment f p} {A : Canonical.BH.Occupation B} {h : R ≥ A.first}
variable {ε δ C : ℝ} {Q : Plan M A i h d ε C δ} {r : Q.Settings}

def guideCeiling (V : Run Q r) (u : Q.timing.Port) : Op V.line.guides :=
  (V.line.number u).P (Set.Iic (guard d R : ℝ))

def kitGuideCeiling (V : Run Q r) (u : Q.timing.Port) : Op Q.base.kit.H :=
  Q.base.kit.split.right.pull
    (Q.base.extras.left.pull (V.line.system.left.pull (guideCeiling V u)))

private theorem kitGuideCeiling_adjoint (V : Run Q r) (u : Q.timing.Port) :
    IsSelfAdjoint (kitGuideCeiling V u) := by
  apply ContinuousLinearMap.isSelfAdjoint_iff'.mpr
  simp only [kitGuideCeiling, guideCeiling, ← pullAdjoint,
    ((V.line.number u).symm _ measurableSet_Iic).adjoint_eq]

theorem kitGuideCeiling_base_commute (V : Run Q r) (u : Q.timing.Port) (t : ℝ) :
    Commute (V.engine.parts.left.pull (kitGuideCeiling V u))
      (V.engine.base.bounded (forward 1 t)) := by
  have hG := V.pulses.joint.freeCount u (Set.Iic (guard d R : ℝ)) measurableSet_Iic t
  have hI : Commute (V.line.system.left.pull (guideCeiling V u))
      (Q.base.charges.bounded (forward 1 t)) := by
    apply onTotal (pairTotal V.line.system)
    rintro ⟨v,w⟩
    simp only [mul_apply_eq_comp, V.line.price, V.line.system.first]
    exact congrArg (fun z => V.line.system.pair z (V.line.rem.bounded (forward 1 t) w))
      (DFunLike.congr_fun hG.eq v)
  have hE : Commute (Q.base.extras.left.pull (V.line.system.left.pull (guideCeiling V u)))
      (Q.base.kit.A.bounded (forward c.hbar (c.length * t))) := by
    apply onTotal (pairTotal Q.base.extras)
    rintro ⟨v,w⟩
    simp only [mul_apply_eq_comp, Q.base.all, Q.base.extras.first]
    exact congrArg (fun z => Q.base.extras.pair z (Q.base.frame.price.bounded (forward 1 t) w))
      (DFunLike.congr_fun hI.eq v)
  have hK : Commute (kitGuideCeiling V u) (unitaryOp (Q.base.kit.free (c.length * t))) := by
    apply onTotal (pairTotal Q.base.kit.split)
    rintro ⟨v,w⟩
    simp only [mul_apply_eq_comp, unitaryOp, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry, Q.base.kit.action, kitGuideCeiling, Q.base.kit.split.second]
    exact congrArg (Q.base.kit.split.pair (x.wait (c.length * t) v)) (DFunLike.congr_fun hE.eq w)
  apply onTotal (pairTotal V.engine.parts)
  rintro ⟨v,w⟩
  simp only [mul_apply_eq_comp, V.engine.sum, V.engine.parts.first]
  exact congrArg (fun z => V.engine.parts.pair z w) (DFunLike.congr_fun hK.eq v)

/-- Whole-guide commutation of the individual operators in the actual paid
schedule. These equalities are on the entire kit carrier. -/
structure PaidGuideCommutations (V : Run Q r) (u : Q.timing.Port) : Prop where
  move : ∀ q, Commute (kitGuideCeiling V u) (V.commands.move.op q)
  oldReceipt : ∀ q, Commute (kitGuideCeiling V u) (V.commands.guides.op q)
  arm : ∀ q, Commute (kitGuideCeiling V u) (V.commands.arm.op q)
  reset : ∀ q, Commute (kitGuideCeiling V u) (V.commands.reset.op q)
  loan : ∀ q, Commute (kitGuideCeiling V u) (V.commands.loanPart q)
  optical : ∀ q, Commute (kitGuideCeiling V u) (V.commands.opticalPart q)
  mix : ∀ v q, Commute (kitGuideCeiling V u) ((V.commands.mix v).op q)
  emit : ∀ v q, Commute (kitGuideCeiling V u) ((V.commands.emit v).op q)
  launch : ∀ v q, Commute (kitGuideCeiling V u) ((V.commands.launch v).op q)
  receive : ∀ v q, Commute (kitGuideCeiling V u) ((V.commands.read v).op q)
  relay : ∀ v j q, Commute (kitGuideCeiling V u) ((V.commands.chain v j).op q)

private theorem commute_finset_sum {H : Hilbert} {ι : Type} {P : Op H}
    (s : Finset ι) (T : ι → Op H) (ht : ∀ i ∈ s, Commute P (T i)) :
    Commute P (∑ i ∈ s, T i) := by
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using Commute.zero_right P
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (ht a (Finset.mem_insert_self a s)).add_right
      (ih (fun i hi => ht i (Finset.mem_insert_of_mem hi)))

theorem PaidGuideCommutations.schedule {V : Run Q r} {u : Q.timing.Port}
    (hc : PaidGuideCommutations V u) (q : ℝ) :
    Commute (kitGuideCeiling V u) (V.engine.schedule q) := by
  rw [V.commands.commands, V.commands.correctionParts]
  exact (((((hc.move q).add_right (hc.oldReceipt q)).add_right (hc.arm q)).add_right
    (hc.reset q)).add_right ((hc.loan q).add_right (hc.optical q))).add_right
      (commute_finset_sum _ _ (fun v _ =>
        ((((hc.mix v q).add_right (hc.emit v q)).add_right (hc.launch v q)).add_right
          (hc.receive v q)).add_right (commute_finset_sum _ _ (fun j _ => hc.relay v j q))))

/-- Under the per-pulse commutators, the actual reached engine lies in the whole-guide low sector at
every time, including the stop and the armed blank. -/
theorem reached_guideCeiling_of_paid (V : Run Q r) (u : Q.timing.Port)
    (hc : PaidGuideCommutations V u) (v : x.H.E) (t : ℝ) :
    V.engine.stock (V.line.system.left.pull (guideCeiling V u)) (V.engine.atTime t v) =
      V.engine.atTime t v := by
  have hi := placedGuideCeiling_engine_start V.pulses.joint.registers u (guard d R) v
  change V.engine.parts.left.pull (placedGuideOperator V.line (guideCeiling V u))
    (V.engine.start v) = V.engine.start v at hi
  have hself : IsSelfAdjoint (guideCeiling V u) :=
    (V.line.number u).symm _ measurableSet_Iic
  rw [placedGuideOperator_eq_stock Q.bank.pose V.line hself] at hi
  change V.engine.parts.left.pull (kitGuideCeiling V u) (V.engine.start v) =
    V.engine.start v at hi
  have he := engine_evolution_commutes_of_schedule V.engine (kitGuideCeiling_adjoint V u)
    (kitGuideCeiling_base_commute V u) hc.schedule t
  change V.engine.parts.left.pull (kitGuideCeiling V u) (V.engine.evolution t (V.engine.start v)) =
    V.engine.evolution t (V.engine.start v)
  have hstep := DFunLike.congr_fun he.eq (V.engine.start v)
  change V.engine.parts.left.pull (kitGuideCeiling V u)
    (V.engine.evolution t (V.engine.start v)) =
    V.engine.evolution t (V.engine.parts.left.pull (kitGuideCeiling V u)
    (V.engine.start v)) at hstep
  simpa only [hi] using hstep

/-- Exact per-port support of the installed tape diagonal given the paid
commutators and the detector calibration, with arbitrary designated flags. -/
theorem installed_diagonal_freshCount_le_or_flag_of_paid (V : Run Q r)
    (flags : Finset Q.tape.String) (letter : Fin 3) (s : Q.tape.String) (u : Q.timing.Port)
    (hc : PaidGuideCommutations V u)
    (hzero : s ∉ flags → guard d R < Driven.units Q.radiation s u →
      ∀ v w : V.line.guides.E, (guideCeiling V u v = v ∧ guideCeiling V u w = w) →
        ⟪v, (V.line.detector V.engine.stop).pull (diag s) w⟫_ℂ = 0)
    (hnonzero : ((stateAt letter).read (V.read.record.pull (diag s))).re ≠ 0) :
    s ∈ flags ∨ Driven.units Q.radiation s u ≤ guard d R :=
  installed_diagonal_freshCount_le_or_flag_of_guide V flags letter s u
    (reached_guideCeiling_of_paid V u hc (Q.incoming (ket letter)) V.engine.stop) hzero hnonzero

end Installed
end QG.Scalar.Records
