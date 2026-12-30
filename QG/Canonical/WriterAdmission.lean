import QG.Canonical.Stations
import QG.Witness.Global
import QG.Witness.Apparatus

/-! Writer access for Theorem 16(iii). The installed Theorems 9–10 writer acts on the
original field stock with the supplied encoded equipment and the installed drive. -/

noncomputable section

open Filter MeasureTheory
open scoped Classical ENNReal InnerProductSpace

namespace QG.Canonical.WriterAdmission

open ScalarModel ScalarModel.Shares ScalarModel.Null Canonical.Stations Witness Recognition

variable {c : Constants} {x : Realized c} {w : Field x} {S : History → Tangent}
variable {e : Background x} {b : ℝ} {χ : Test} {H : Harmonics} {P : Prior e χ b H}
variable {N : ℕ} {L C : ℝ} {k : Scale N} {A : Slots P k} {T : PilotPlan w P N L C}
variable {C₅ : Encoder} {E : Code k C₅} {β : P.box}

abbrev RequestHistory := ℕ × (ℕ → ℝ)
abbrev Grant (x : Realized c) := ℕ → ℝ → (K : Hilbert) → State K → Request x.H → Prop

/-- Product observables determine a normal state on the entire split. -/
private theorem sameProduct {J₁ J₂ J₃ : Hilbert} (J : Split J₁ J₂ J₃)
    {σ τ : State J₃}
    (h : ∀ B D, σ.read (J.left.pull B * J.right.pull D) =
      τ.read (J.left.pull B * J.right.pull D)) : SameState σ τ := by
  have onPairs (u v : J₁.E) (a d : J₂.E) :
      InnerProductSpace.rankOne ℂ (J.pair u a) (J.pair v d) =
        J.left.pull (InnerProductSpace.rankOne ℂ u v) *
          J.right.pull (InnerProductSpace.rankOne ℂ a d) := by
    apply ContinuousLinearMap.ext_on J.full
    rintro _ ⟨z, q, rfl⟩
    rw [mul_apply_eq_comp, J.second, J.first]
    apply eqByTotal (pairTotal J)
    rintro ⟨y, f⟩
    simp only [InnerProductSpace.rankOne_apply, inner_smul_right, J.inner]
    ring
  let r := InnerProductSpace.rankOne (E := J₃.E) (F := J₃.E) ℂ
  have pairRead (u v : J₃.E) : σ.read (r u v) = τ.read (r u v) := by
    have fixLeft (y : J₁.E) (a : J₂.E) (z : J₃.E) :
        σ.read (r (J.pair y a) z) = τ.read (r (J.pair y a) z) := by
      have eq : (readFunctional σ).comp (r (J.pair y a)) =
          (readFunctional τ).comp (r (J.pair y a)) := by
        apply ContinuousLinearMap.ext_on J.full
        rintro _ ⟨v, d, rfl⟩
        change σ.read (InnerProductSpace.rankOne ℂ (J.pair y a) (J.pair v d)) =
          τ.read (InnerProductSpace.rankOne ℂ (J.pair y a) (J.pair v d))
        rw [onPairs]
        exact h _ _
      exact DFunLike.congr_fun eq z
    have eq : (readFunctional σ).comp (r.flip v) =
        (readFunctional τ).comp (r.flip v) := by
      apply ContinuousLinearMap.ext_on J.full
      rintro _ ⟨y, a, rfl⟩
      exact fixLeft y a v
    exact DFunLike.congr_fun eq u
  obtain ⟨ι, b, _⟩ := exists_hilbertBasis ℂ J₃.E
  exact sameAtBasis b (fun i j => pairRead (b i) (b j))

variable (W : Writer w S P A E β L C)

structure FreeCharge where
  total : Spectrum W.lab.H
  free : ∀ t, total.bounded (forward c.hbar t) = unitaryOp (W.lab.free t)
  mean : ∀ σ ρ τ, Reduced W.lab.split.left.pull σ ρ → Reduced W.lab.split.right.pull σ τ →
    σ.mean total = ρ.mean x.D.energy + τ.mean W.lab.A

def startChannel : Channel k.Message W.lab.H := Classical.choose W.initial.1

theorem startPull (B : Op W.lab.H) : (startChannel W).pull B = W.start B :=
  (Classical.choose_spec W.initial.1 B).symm

/-- Keep the joint writer channel from the message at every partial time. -/
def jointChannel (t : ℝ) : Channel k.Message W.lab.H where
  toOperation := feed (startChannel W) (rotation (W.U t)).toOperation
  total := by
    change (startChannel W).pull ((rotation (W.U t)).pull 1) = 1
    rw [(rotation (W.U t)).total, (startChannel W).total]

theorem jointPull (t : ℝ) (B : Op W.lab.H) : (jointChannel W t).pull B = W.powerPrefix t B := by
  change (startChannel W).pull ((rotation (W.U t)).pull B) = _
  rw [startPull, rotationPull]
  rfl

theorem jointIdle {R : Type} [Countable R] (ρ : Density (Idle k.Message R)) (t : ℝ) :
    ∃ σ : Density (Idle W.lab.H R), ∀ i j B,
      block σ i j B = block ρ i j (W.powerPrefix t B) := by
  obtain ⟨σ, hσ, _⟩ := extendedState (jointChannel W t) ρ
  exact ⟨σ, fun i j B => (hσ i j B).trans (congrArg (block ρ i j) (jointPull W t B))⟩

def writerPrefix (equipment : State W.lab.equipment) (t : ℝ) : Pull x.H W.lab.H :=
  (partialExpectation W.lab.split equipment).pull ∘ pullOp (W.U t)

theorem prefixRead {ρ : State k.Message} {equipment : State W.lab.equipment}
    (h : Reduced W.ports ρ equipment) (t : ℝ) (B : Op W.lab.H) :
    W.field.read (writerPrefix W equipment t B) = ρ.read (W.powerPrefix t B) := by
  let attach := partialExpectation W.lab.split equipment
  obtain ⟨τ, hτ⟩ := channelState attach W.field
  obtain ⟨σ, hσ⟩ := channelState (startChannel W) ρ
  have eq : SameState τ σ := sameProduct W.lab.split fun X Y => by
    rw [← hτ, ← hσ, startPull, W.initial.2.2]
    change W.field.read ((partialExpectation W.lab.split equipment).pull _) = _
    rw [(blankFresh W.lab.split equipment).2, readScale, h Y, readScale, mul_comm]
  change W.field.read (attach.pull (pullOp (W.U t) B)) = ρ.read (W.start (pullOp (W.U t) B))
  rw [hτ, eq, ← hσ, startPull]

def work (equipment : State W.lab.equipment) (t : ℝ) : ℝ≥0∞ :=
  billedWork W.F (writerPrefix W equipment) W.field 0 (3*L*W.σ) t

theorem partialWork {ρ : State k.Message} {equipment : State W.lab.equipment}
    (h : Reduced W.ports ρ equipment) (t : ℝ) : work W equipment t = W.powerBill ρ t := by
  simp only [work, Writer.powerBill, billedWork, inputWork, operatorInputWork, inputPower,
    operatorInputPower, prefixRead W h]

def writerInstrument (equipment : State W.lab.equipment) :
    Instrument x.H W.lab.H RequestHistory Unit :=
  channelFamily (fun _ => apparatusChannel W.lab.split equipment (W.U (3*L*W.σ)))
    (fun _ _ => measurable_const)

def history : RequestHistory := (0, fun _ => 0)

theorem instrumentPull (equipment : State W.lab.equipment) (s : RequestHistory) (B : Op W.lab.H) :
    ((writerInstrument W equipment).event s Set.univ).pull B = writerPrefix W equipment (3*L*W.σ) B := by
  rw [writerInstrument, channelPull]
  change (partialExpectation W.lab.split equipment).pull
    (sandwich (unitaryOp (W.U (3*L*W.σ))) B) = _
  let U := W.U (3*L*W.σ)
  have h : (unitaryOp U).adjoint = unitaryOp U.symm := U.adjoint_eq_symm
  change (partialExpectation W.lab.split equipment).pull
    ((unitaryOp U).adjoint.comp (B.comp (unitaryOp U))) = _
  rw [h]
  rfl

theorem writtenRead {ρ : State k.Message} {equipment : State W.lab.equipment}
    (h : Reduced W.ports ρ equipment) (B : Op W.lab.H) :
    W.field.read (((writerInstrument W equipment).event history Set.univ).pull B) =
      ρ.read (W.written B) := by
  rw [instrumentPull]
  exact prefixRead W h _ _

theorem pilotRead {ρ : State k.Message} {equipment : State W.lab.equipment}
    (h : Reduced W.ports ρ equipment) (B : Op x.H) :
    W.field.read (((writerInstrument W equipment).event history Set.univ).pull
      (W.lab.split.left.pull (waitMap x (L*(T.ready-3*W.σ)) B))) = ρ.read (atPilot T W B) :=
  writtenRead W h _

theorem blankAtPilot (T : PilotPlan w P N L C) :
    ∃ blank : State x.H, Reduced (waitMap x (L*T.ready)) W.field blank := by
  obtain ⟨blank, h⟩ := channelState (rotation (x.wait (L*T.ready))) W.field
  exact ⟨blank, fun B => (h B).symm.trans (congrArg W.field.read (rotationPull _ B))⟩

def workBudget : ℝ := C*c.hbar*(N:ℝ)^4/(L*b)

def peak : ℝ := stateMean W.field x.D.energy + 2 * workBudget (c := c) (N := N) (L := L) (C := C) (b := b)

def request (Q : FreeCharge W) (equipment : State W.lab.equipment) : Request x.H where
  port := W.lab.H
  outcome := Unit
  background := P.z β.val
  stock := W.field
  history := history
  clock := Q.total
  controls := [fun t => (partialExpectation W.lab.split equipment).pull (W.F t)]
  peak := peak W
  work := (work W equipment (3*L*W.σ)).toReal
  proposed := writerInstrument W equipment

theorem priceAt (Q : FreeCharge W) (hprice : W.price) {ρ : State k.Message}
    {equipment : State W.lab.equipment} (h : Reduced W.ports ρ equipment)
    {t : ℝ} (ht : t ∈ Set.Icc 0 (3*L*W.σ)) :
    work W equipment t ≤ ENNReal.ofReal (workBudget (c := c) (N := N) (L := L) (C := C) (b := b)) ∧
      ∃ σ : State W.lab.H, Reduced (writerPrefix W equipment t) W.field σ ∧
        σ.mean Q.total ≠ ⊤ ∧ stateMean σ Q.total + |(σ.read (W.F t)).re| ≤ peak W := by
  obtain ⟨hb, σ, hσ, hcharge, hdrive⟩ := hprice.2.2.2.2 t ht ρ
  obtain ⟨field, localEquipment, hf, he, henergy, hnonneg⟩ := hcharge
  have hmean := Q.mean σ field localEquipment hf he
  refine ⟨(partialWork W h t).trans_le hb, σ, fun B => (hσ B).trans (prefixRead W h t B).symm, ?_, ?_⟩
  · rw [hmean]
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top henergy
  · have hm := (ENNReal.toReal_mono ENNReal.ofReal_ne_top henergy).trans_eq (ENNReal.toReal_ofReal hnonneg)
    rw [stateMean, hmean]
    unfold peak workBudget
    linarith

theorem finiteWork (Q : FreeCharge W) (hprice : W.price) {ρ : State k.Message}
    {equipment : State W.lab.equipment} (h : Reduced W.ports ρ equipment) :
    work W equipment (3*L*W.σ) ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (priceAt W Q hprice h ⟨W.actual.1, le_rfl⟩).1

/-- The writer, its generator and its evolution are fixed before the
message. Only the supplied encoded equipment enters the command. -/
def OnNetwork (U : Network w S P) (grant : Grant x) : Prop :=
  ∀ᶠ n in atTop, ∀ L h, let A := U.system n L h
    ∀ β : P.box, let W := A.write β
      ∃ Q : FreeCharge W, W.price ∧ ∀ ρ : State (U.k n).Message,
        ∃ equipment : State W.lab.equipment,
          Reduced W.ports ρ equipment ∧ grant n L W.lab.equipment equipment (request W Q equipment)

end QG.Canonical.WriterAdmission
