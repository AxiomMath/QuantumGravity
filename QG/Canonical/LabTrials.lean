import QG.Canonical.CheckPorts

/-! Shared pilot, operated history and signed physical bill for supplementary
openings. Both kinds of finite input have the same returned-flag construction. -/

noncomputable section
open Filter MeasureTheory
open scoped Classical ENNReal Topology InnerProductSpace
namespace QG.Canonical.Timing
open ScalarModel ScalarModel.Lab

variable {c : Constants} {x : Realized c} {w : Field x} {ι : Type} [Fintype ι]

def Check.alternative (z : Check) (direct : Bool) : Prop :=
  match z.port with
  | .standby | .paired => True
  | .memory _ | .record _ => direct = true

structure TrialPilot (A : OscFrame w ι) where
  entry : Pilot ι
  dials : Dials A entry
  tag : ℤ
  switch : ℝ → ℝ

structure TrialGrid (A : OscFrame w ι) where
  entrance : Bool → TrialPilot A
  terminal : Pilot ι
  endDials : Dials A terminal
  endTag : ℤ
  endSwitch : ℝ → ℝ

def TrialGrid.slots {A : OscFrame w ι} (P : TrialGrid A) (direct : Bool) :=
  Set.range (P.entrance direct).entry ∪ Set.range P.terminal

def trialLighting (T : Installation w ι) (z : Check) (S : ℝ) (n : ℕ) (C : ℝ)
    (P : TrialGrid T.modes) (y : Means ι) : Prop :=
  let d := c.length * cell S n
  (∀ i k, ContDiff ℝ (k : ℕ) (y i)) ∧
  (∀ b ∈ Set.Icc (-1 : ℝ) 4, ∀ i,
    (∀ direct, z.alternative direct → i ∉ P.slots direct) → y i b = 0) ∧
  printed T.shapes P.terminal (c.length • z.centre S n true) d C ∧ |(P.endTag : ℝ)| ≤ C ∧
  switchAt true (z.whenRead S n .second) (cell S n) P.endSwitch ∧
  ∀ direct, z.alternative direct →
    let p := P.entrance direct
    printed T.shapes p.entry (c.length • z.centre S n direct) d C ∧
    Disjoint (Set.range p.entry) (Set.range P.terminal) ∧
    |(p.tag : ℝ)| ≤ C ∧
    switchAt z.site.accept (z.whenOffered S n direct) (cell S n) p.switch ∧
    ∀ b ∈ Set.Icc (-1 : ℝ) 4,
      |S * deriv p.switch (S*b)| + |S * deriv P.endSwitch (S*b)| ≤ C*n ∧
      ∀ i, y (p.entry i) b = gain n * targetRow S p.tag p.switch (S*b) i ∧
        y (P.terminal i) b = gain n * targetRow S P.endTag P.endSwitch (S*b) i

variable {A : OscFrame w ι} {β : Type} [Fintype β] {press : β → (ι → ℕ) → ι → ℕ}
  {D : Ordinary A} {L : Pilot ι} {W : Dials A L} {o : Fresh A press}
  {n j q : ℕ} {S t δ : ℝ} {tag : ℤ}

/-- Both flag rows come from the isometric offer on the actual entrance stock. -/
def freshBranch (o : Fresh A press) (l : β) : Option β → Op x.H
  | none => (o.write l).toContinuousLinearMap * o.accept
  | some k => if k = l then o.reject else 0

structure ComparedTrial (D : Ordinary A) (o : Fresh A press) (W : Dials A L)
    (n : ℕ) (S : ℝ) (tag : ℤ) (t : ℝ) where
  angle : Values → ℝ
  smooth : ∀ k : ℕ, ContDiff ℝ k angle
  decides : ∀ y, angle y ∈ Set.Icc 0 (Real.pi/2) ∧
    (passes n y (targetRow S tag (fun _ => 1) t) 1 → angle y = Real.pi/2) ∧
    (¬passes n y (targetRow S tag (fun _ => 1) t) 2 → angle y = 0)
  accept : o.accept = W.joint.bounded (fun y => ↑(Real.sin (angle y)) : Values → ℂ)
  reject : o.reject = W.joint.bounded (fun y => ↑(Real.cos (angle y)) : Values → ℂ)
  meter : Spectral x.H Values
  axes : ∀ i E, MeasurableSet E →
    meter.P {y | y i ∈ E} = (w.freeΦ (A.q (L i))).P E
  write : β → Iso x.H x.H
  doubles : ∀ l a v, write l (D.V a v) = D.V (press l a) v

def ComparedTrial.row (E : ComparedTrial D o W n S tag t) (l : β) :
    Option β → Op x.H
  | none => (E.write l).toContinuousLinearMap *
      E.meter.bounded (fun y => ↑(Real.sin (E.angle y)) : Values → ℂ)
  | some k => if k = l then
      E.meter.bounded (fun y => ↑(Real.cos (E.angle y)) : Values → ℂ) else 0

omit [Fintype ι] in
theorem ComparedTrial.control (E : ComparedTrial D o W n S tag t) : o.control W n S t tag :=
  ⟨E.angle, E.smooth, E.decides, E.accept, E.reject⟩

omit [Fintype ι] in
theorem freshBranch_reject (o : Fresh A press) (l k : β) (h : k ≠ l) :
    freshBranch o l (some k) = 0 ∧ freshBranch o l (some l) = o.reject := by
  simp [freshBranch, h]

variable {y : Means ι} {g : List (Step ι)} {l : List (ℝ × ℝ)}
variable (U : StockBand A j δ) {H : Circle U.D (physicalS j) δ y g l}

def trialOperated (q : ℕ) (stop : ℝ) (ρ τ : State x.H)
    (E : ComparedTrial U.D o W n (physicalS j) tag t) :=
  ∀ l f, ∀ a ∈ Set.Icc t stop,
    let v := fun i => x.wait (c.length*(a-t)) (freshBranch o l f (bareColumn ρ j t i))
    let u := fun i X => lowWait U X (a-t) (E.row l f (lowColumn U τ t i X))
    costThrough U q a v u ∧
    ∀ l' f', ∀ b ∈ Set.Icc (-physicalS j) t,
      costThrough U q b
        (fun i => x.wait (c.length*(b-t))
          ((freshBranch o l' f').adjoint (x.wait (c.length*(t-a)) (v i))))
        (fun i X => lowWait U X (b-t)
          ((E.row l' f').adjoint (lowWait U X (t-a) (u i X))))

def trialFollows (P : Trajectory H) (z : Check) (stop : ℝ) (τ σ : State x.H)
    (E : ComparedTrial U.D o W n (physicalS j) tag t) :=
  let initial := fun i => pilotShift A y (σ.vec i)
  (∀ a ∈ Set.Icc (-physicalS j) t, closeColumns U (lowColumn U τ a)
    (fun i => liftPacket U.modes H (.inr z) a (fun θ => P.U θ a (initial i)))) ∧
  ∀ l f, ∀ a ∈ Set.Icc t stop, closeColumns U
    (fun i X => lowWait U X (a-t) (E.row l f (lowColumn U τ t i X)))
    (fun i => liftPacket U.modes H (.inr z) a (fun θ =>
      P.U θ a ((P.U θ t).symm (E.row l f (P.U θ t (initial i))))))

/-- The input and field pullback are those of the selected offer. The
laboratory's carrier comparison uses this same shot at every radius. -/
structure TrialShot (x : Realized c) where
  input : Hilbert
  admitted : Set (State input)
  start : State x.H
  date : ℝ
  stop : ℝ
  field : ℝ → Pull input x.H

def trialShot (o : Fresh A press) (inputs : Set (State (Register β)))
    (ρ : State x.H) (t stop : ℝ) : TrialShot x :=
  ⟨Register β, inputs, ρ, t, stop, o.output⟩

def trialEnclosed {d : ℕ} (Z : Aperture w j d) (shot : TrialShot x) (ε : ℝ) :=
  (∀ a ∈ Set.Icc (-physicalS j) shot.date, ∃ ρ,
    Reduced (waitMap x ((a+physicalS j)*c.length)) shot.start ρ ∧ Lab.confidence Z ρ ε) ∧
  ∀ input ∈ shot.admitted, ∀ a ∈ Set.Icc shot.date shot.stop,
    ∃ ρ, Reduced (shot.field (a-shot.date)) input ρ ∧ Lab.confidence Z ρ ε

def trialStamp (S : ℝ) (n : ℕ) (tag : ℤ) (stop : ℝ)
    (slots : List (ℝ × ℝ)) (y : Values) : Stamp :=
  let now := S*(y 7 / gain n - 1/2)
  if passes n y (targetRow S tag (fun _ => 1) stop) 1 then
    encodeStamp ((slots.filter fun z => decide (z.1 ≤ now)).map fun z => z.1 - (now-stop))
  else encodeStamp []

def trialConfidence (P : TrialGrid A) (direct : Bool) (slots : List (ℝ × ℝ))
    (o : Fresh A press) (inputs : Set (State (Register β))) (S : ℝ) (n : ℕ)
    (δ t stop : ℝ) {m : ℕ} (dates : Fin m → ℝ) :=
  let A₇ := w.Φ (A.q ((P.entrance direct).entry 7))
  let stamp := trialStamp S n P.endTag stop slots
  let event := stampEvent (δ * window S n)
    ((slots.filter fun a => decide (a.1 ≤ stop)).map Prod.fst)
  let path := fun outcomes => pathPull x A₇ S n dates outcomes t
  let leg := fun (B : Op x.H) (F : Op (Register (Option β))) =>
    o.split.left.pull B * o.split.right.pull F
  Measurable stamp ∧
  (∀ input ∈ inputs,
    (∑ i, Real.sqrt (probability input
      (o.output (dates i-t) (A₇.P (Timing.confidence S n (dates i))ᶜ)))) ≤ δ) ∧
  (∃ (actual : Pull (Register β) o.joint) (total : Channel (Register β) o.joint),
    FullFlags o.supply o.split o.split (waitMap x ((stop-t)*c.length)) actual ∧
    (∀ B F, total.pull (leg B F) =
      ∑ outcomes : Fin m → Bool, o.supply.output.pull (leg (path outcomes B) F)) ∧
    ErrorLE total.pull actual δ inputs) ∧
  ∀ input ∈ inputs, 1 - δ ≤ probability input
    (o.supply.output.pull (leg (path (fun _ => true) (P.endDials.joint.P (stamp ⁻¹' event))) 1))

def trialPassage (z : Check) (P : TrialGrid A) (direct : Bool) (slots : List (ℝ × ℝ))
    (ρ : State x.H) (o : Fresh A press) (inputs : Set (State (Register β)))
    (S : ℝ) (n : ℕ) (δ Δ t : ℝ) :=
  let stop := z.whenRead S n .second
  let clock := w.Φ (A.q ((P.entrance direct).entry 7))
  0 < S ∧ 0 < n ∧ -S ≤ t ∧ t ≤ stop ∧ S*Δ < δ*window S n ∧
  ∀ a ∈ Set.Icc t stop,
    ∃ (k m : ℕ) (pre : Fin (k+1) → ℝ) (post : Fin (m+1) → ℝ),
      mesh pre (-S) t S n ∧ mesh post t stop S n ∧ a ∈ Set.range post ∧
      (∀ b ∈ slots,
        if b.1 < t then traversed pre S δ Δ n b
        else if b.1 ≤ stop then traversed post S δ Δ n b
        else stop + S*Δ < b.1 - b.2/2) ∧
      (∑ i, Real.sqrt (probability ρ (waitMap x ((pre i+S)*c.length)
        (clock.P (Timing.confidence S n (pre i))ᶜ)))) ≤ δ ∧
      trialConfidence P direct slots o inputs S n δ t stop post

def trialHistory {d : ℕ} (Z : Aperture w j d) (steps n q : ℕ)
    (P : Trajectory H) (z : Check) (grid : TrialGrid A) (direct : Bool)
    (ρ τ σ : State x.H) (t : ℝ) (o : Fresh A press) (inputs : Set (State (Register β))) :=
  let S := physicalS j
  let stop := z.whenRead S n .second + window S n
  let p := grid.entrance direct
  before U q t ρ τ ∧ trialEnclosed Z (trialShot o inputs ρ t stop) (perCut n steps δ) ∧
  trialPassage z grid direct l ρ o inputs S n δ H.Δ t ∧
  ∃ E : ComparedTrial U.D o p.dials n S p.tag t,
    trialOperated U q stop ρ τ E ∧ trialFollows U P z stop τ σ E

/-- The physical joint energy-momentum law, including both signs of momentum. -/
def physicalLaw (x : Realized c) (ρ : State x.H) : Measure Four :=
  Measure.sum (fun i => x.C.charge.law (ρ.vec i))

def fourMean (x : Realized c) (ρ : State x.H) : Four :=
  ∫ p, p ∂physicalLaw x ρ

def FiniteCharge (x : Realized c) (ρ : State x.H) : Prop :=
  Integrable (fun p : Four => p) (physicalLaw x ρ)

/-- The measured subsystem is the entire outgoing physical field. The
finite right leg records the return. Its associated effects remain in
the joint law even when the billed charge is read with the flag ignored. -/
def PassageCharge {K : Hilbert} (supply : Supply β x.H K)
    (split : Split x.H (Register (Option β)) K) (dt : ℝ) (input : State (Register β))
    (field : State x.H) :=
  ∃ (joint : State K) (actual : Pull (Register β) K),
    FullFlags supply split split (waitMap x (c.length*dt)) actual ∧
    Reduced actual input joint ∧ Reduced split.left.pull joint field ∧
    FiniteCharge x field ∧
    ∀ E, MeasurableSet E →
      (physicalLaw x field).real E = probability joint (split.left.pull (x.C.charge.P E))

omit [Fintype ι] in
theorem PassageCharge.fieldReduced {K : Hilbert}
    {supply : Supply β x.H K} {split : Split x.H (Register (Option β)) K}
    {dt : ℝ} {input : State (Register β)} {field : State x.H}
    (h : PassageCharge supply split dt input field) :
    Reduced (supply.output.pull ∘ split.left.pull ∘ waitMap x (c.length*dt)) input field := by
  obtain ⟨joint, actual, ⟨_, _, law⟩, inputLaw, fieldLaw, _, _⟩ := h
  intro B
  have push := law B 1
  simp only [split.right.total, mul_one] at push
  rw [fieldLaw B, inputLaw _, push]
  rfl

/-- The charge increment is signed on all four components. Signed work is
read against the very same opening, with a vacant input at the same date. -/
def passageDebit {K : Hilbert} (supply : Supply β x.H K)
    (split : Split x.H (Register (Option β)) K) (zero : β) (input : State (Register β))
    (dt : ℝ) (debit : Four) (work : ℝ) (j : ℕ) (δ : ℝ) :=
  FiniteCharge x supply.stock ∧ ∃ actual blank,
    PassageCharge supply split dt input actual ∧
    PassageCharge supply split dt (stateAt zero) blank ∧
    debit = fourMean x actual - fourMean x supply.stock ∧
    work = (fourMean x actual - fourMean x blank).1 ∧ |work| ≤ δ*c.mass ∧
    Prices x j δ blank actual ∧ Prices x j δ blank blank

def programDebit (T : Installation w ι) (s : Program) (j n : ℕ) (δ t : ℝ) :=
  let o := T.openAt s t
  let S := physicalS j
  Reduced (waitMap x ((t+S)*c.length)) (T.install s) o.supply.stock ∧
  FiniteCharge x o.supply.stock ∧ installedStock x j (T.install s) δ ∧
  clockRead T s S n t o.supply.stock ∧ o.fails s δ ∧
  (∀ a ∈ Set.Icc (-S) t, ∃ ρ, Reduced (waitMap x ((a+S)*c.length)) (T.install s) ρ ∧
    FiniteCharge x ρ ∧ Prices x j δ o.supply.stock ρ) ∧
  ∀ input ∈ allowed, ∀ a ∈ Set.Icc t (terminal s S n .second + window S n),
    ∃ debit work, passageDebit o.supply o.split (0,0) input (a-t) debit work j δ

end QG.Canonical.Timing
