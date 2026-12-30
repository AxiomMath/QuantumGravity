import QG.ScalarModel.ResolvedStress
import QG.ScalarModel.LabPilotGrid
import QG.ScalarModel.LabEnclosures
import QG.ScalarModel.Radiation

/-! Theorem 6 including the through reading and C3 counter-test. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal ComplexOrder ComplexConjugate
namespace QG.ScalarModel

open scoped Classical
variable {c : Constants} {x : Realized c} {w : Field x} {ι : Type} [Fintype ι]

def isometryMatrix {α : Type} [Fintype α] {H : Hilbert} (V : α → H.E) :
    Pull (Register α) H :=
  fun B => ∑ i, ∑ j, ⟪V i,B (V j)⟫_ℂ • mu i j

namespace Lab

def TTShape (q : TT) : Prop :=
  ∃ (C : Mat3) (g : Test), C.IsSymm ∧ HasCompactSupport g ∧
    ∀ i j k, transform (q.val i j) k = ‖k‖^6 * TTproject k C i j * transform g k

def RailShape (z : Slice) (tensor : Bool) (p : Space3) (d : ℝ) : Prop :=
  SliceSupport z (Metric.ball p (0.4*d)) ∧
    if tensor then z.2 = 0 ∧ TTShape z.1
    else z.1 = 0 ∧ ∃ (g : Test) (i : Axis), HasCompactSupport g ∧ ∀ y, z.2 y = partialD g i y

def located (F : ι → Slice) (I : Rails ι) (p : Space3) (d : ℝ) :=
  live I ∧ ∀ i b, RailShape (F (I i b)) i p d

def shellStock (c : Constants) (j : ℕ) {n : ℕ} (k : Shell n) (a : Spins n) : Prop :=
  let h := fun i => c.hbar*‖k i‖/c.mass
  ∃ b : Fin 40 ↪ Fin n,
    (∀ l, a (b l) = sc ∧ |h (b l) - (100 + (l.val:ℝ))*carrier j| < (j:ℝ)^(-3:ℤ) ∧
      (if l.val % 4 = 0 ∨ l.val % 4 = 3 then 0 < k (b l) 2 else k (b l) 2 < 0)) ∧
    (∑ i, if h i < 1 then h i else 0) ≤ 1 ∧
    (∀ i, i ∉ Set.range b → h i < 1) ∧ n ≤ j^2+40 ∧ ‖(freeTotal c.hbar k).2‖ ≤ c.mass

def installedStock (x : Realized c) (j : ℕ) (σ : State x.H) (ε : ℝ) : Prop :=
  (∑' b : ℕ, ∑' n : ℕ, ∫⁻ k, ∑ a : Spins n,
    if shellStock c j k a then ENNReal.ofReal (‖x.F.wave n (x.J.symm (σ.vec b)) k a‖^2)
    else 0) ≥ ENNReal.ofReal (1-ε)

def schedule (s : Program) (S : ℝ) (n : ℕ) : List (ℝ × ℝ) :=
  let links := if s.trial = .long then List.ofFn (fun r : Fin n => slot s S n (r.val+1))
    else if s.trial = .writer then [(guard s S - link S n,link S n/4)] else []
  let land := if s.trial = .writer ∨ s.trial = .long then [delivery s S n] else []
  links ++ land ++ if s.writer then [gate s S n false,gate s S n true] else []

def correctTimes (s : Program) (S : ℝ) (n : ℕ) (δ : ℝ) (r : List ℝ) :=
  List.Forall₂ (fun t a => |t - a.1| ≤ δ * window S n) r
    ((schedule s S n).filter (fun a => decide (a.1 ≤ terminal s S n .second)))

structure Installation (w : Field x) (ι : Type) [Fintype ι] where
  modes : OscFrame w ι
  shapes : ι → Slice
  install : Program → State x.H
  openAt : Program → ℝ → Opening modes
  station : ℕ → Rails ι
  stage : Program → Rails ι
  rails : Program → Use → Rails ι
  write : Program → Writers ι
  pilot : Program → Pilot ι
  output : Program → Pilot ι
  label : Program → ℤ
  switch : Program → ℝ → ℝ
  triggers : Program → Instrument x.H x.H (ℕ × (ℕ → ℝ)) (ℕ × (ℕ → ℝ))
  clock : Program → Algebra x.H

def Addressed (T : Installation w ι) (S : ℝ) (n : ℕ) :=
  let d := c.length * cell S n
  StationAxes T.modes d T.shapes ∧
  (∀ i ≤ n, located T.shapes (T.station i) (((i:ℝ)*link S n*c.length) • axis 2) d) ∧
  ∀ s, T.clock s = T.modes.axes (Set.range (T.output s)) ∧
       let p := c.length • readPoint s S
       T.clock s ⊆ supportedLabels x (Metric.ball p d) ∧
       ((s.trial = .writer ∨ s.trial = .long) → located T.shapes (T.stage s) p d) ∧
       (∀ k, located T.shapes (T.rails s k) p d) ∧
       Function.Injective (fun y : Bool × Bool × Fin 4 => T.write s y.1 y.2.1 y.2.2) ∧
       (∀ j b i, RailShape (T.shapes (T.write s j b i)) true p d) ∧
       (∀ i, i = 0 ∨ 7 ≤ i.val →
         RailShape (T.shapes (T.pilot s i)) true (c.length • sourcePoint s S n) d ∧
         RailShape (T.shapes (T.output s i)) true p d) ∧
       (∀ k : ℕ, ContDiff ℝ k (T.switch s)) ∧
       (∀ t, |t - offer s S n| ≤ 0.01*cell S n →
         let o := T.openAt s t
         located T.shapes o.input (c.length • sourcePoint s S n) d ∧
         (s.trial = .long → o.input = T.station 0) ∧
         o.pilots = Set.range (T.pilot s) ∧ T.switch s t = if s.accept then 1 else 0)

def wiring (T : Installation w ι) (S : ℝ) (n : ℕ) : Wiring ι :=
  ⟨fun s => (T.openAt s (offer s S n)).input,T.station,T.stage,T.rails,T.write⟩

def separate (I J : Rails ι) :=
  Disjoint (Set.range (Function.uncurry I)) (Set.range (Function.uncurry J))

def heads (P : Pilot ι) := P '' {i | i = 0 ∨ 7 ≤ i.val}

def marked (T : Installation w ι) (S : ℝ) (n : ℕ) (s : Program)
    (Q : PilotGrid T.modes (T.pilot s) n) :=
  let I := places (wiring T S n) s n ∪ heads (T.pilot s) ∪ heads Q.last ∪
    ⋃ i, heads (Q.relay i)
  let d := c.length * cell S n
  (∀ i, ∀ k ∈ heads (Q.relay i),
    RailShape (T.shapes k) true (c.length • gridPoint S n i) d) ∧
  ∃ a : ι → Space3, ∃ r : ι → ℝ,
    (∀ k ∈ I, 0 < r k ∧ r k < 0.4*d ∧ SliceSupport (T.shapes k) (Metric.ball (a k) (r k))) ∧
      I.PairwiseDisjoint (fun k => Metric.ball (a k) (r k))

def confined (E : Envelopes) (C : ℝ) :=
  ∀ i, tsupport (envelopeTransform (E.F i)) ⊆ Metric.ball 0 C ∧
    (∫ r, ‖r‖^2 * ‖E.F i r‖^2) ≤ C

/-- A common energy band and one compressed operator run all settings.
The same input slot is used throughout a guard. -/
def internals (T : Installation w ι) (j n q : ℕ) (C δ : ℝ) :=
  let S := physicalS j
  let R := wiring T S n
  Function.Injective T.label ∧ ∃ U : StockBand T.modes j δ, confined U.E C ∧
    ∃ d steps, ∃ Z : Aperture w j d,
    (pricedMesh Z n q steps U.E.ξ ∧ readBounds Z C ∧ approximates Z T.modes U.modes δ) ∧
    ∀ s, joins R s n ∧
      ((s.trial = .writer ∨ s.trial = .long) →
        separate (R.origin s) (R.stage s) ∧ ∀ k, separate (R.stage s) (R.port s k)) ∧
      ∃ Q : PilotGrid T.modes (T.pilot s) n,
        Q.last = T.output s ∧ marked T S n s Q ∧ stencil Q R T.shapes s S C ∧
        lighting Q s S C (T.label s) (T.switch s) ∧
        printedTimes Q.endRead s S n (T.label s+1) (schedule s S n) (T.triggers s) ∧
        ∃ (H : Circle U.D S δ Q.y (program R s n) (schedule s S n)) (τ : State x.H),
          blockClock U.modes H U.d s ∧ prepared U.modes H s τ ∧
          demodulated U.labels U.E (T.install s) τ δ ∧
          ∀ t, |t - offer s S n| ≤ 0.01*cell S n →
            let o := T.openAt s t
            o.input = R.origin s ∧
            o.supply.localAt o.split (supportedLabels x
              (Metric.ball (c.length • sourcePoint s S n) (c.length * cell S n))) ∧
            timing Q s S δ (T.label s) (T.switch s) t (T.install s) o ∧
            checkedHistory Z s n t (perCut n steps δ) (T.install s) o ∧
            before U q t (T.install s) τ ∧
            ∃ E : Compared U.D o Q.source n S (T.label s) t,
              operated U q (terminal s S n .second + window S n) (T.install s) τ E

def clockRead (T : Installation w ι) (s : Program) (S : ℝ) (n : ℕ) (t : ℝ)
    (σ : State x.H) : Prop :=
  let target : Fin 10 → ℝ := ![1,0,0,0,0,0,0,t/S+1/2,T.label s,T.switch s t]
  ∀ i, let A := w.Φ (T.modes.q (T.pilot s i))
       let scale := (n:ℝ)^12
       (σ.read (A.P {q | |q/scale - target i| ≤ if i.val ≤ 7 then
           (n:ℝ)^(-5:ℤ) else 1/5})).re ≥ 1 - (n:ℝ)⁻¹

def offerBox (s : Program) (S : ℝ) (n : ℕ) :=
  {p : Four | |p.1-offer s S n/S| ≤ 0.01*cell S n/S ∧
    ‖p.2-S⁻¹ • sourcePoint s S n‖ ≤ link S n/S}

def readBox (s : Program) (S : ℝ) (n : ℕ) (k : Use) :=
  {p : Four | |p.1-terminal s S n k/S| ≤ 0.01*cell S n/S ∧
    ‖p.2-S⁻¹ • readPoint s S‖ ≤ link S n/S}

def Prices (x : Realized c) (j : ℕ) (ε : ℝ) (blank ρ : State x.H) :=
  let S := physicalS j
  chargeError x ρ (c.mass*baseMass j,0) (ε*c.mass) ∧
    |stateMean ρ x.D.energy - stateMean blank x.D.energy| ≤ ε*c.mass ∧
    MeanBound ρ x.D.energy (c.mass*S^(0.05:ℝ)) ∧
    probability ρ (x.D.energy.P (Set.Ioi (c.mass*S^(0.1:ℝ)))) ≤ S^(-0.05:ℝ)

/-- Choose both developments for the entire history before checking
the proper averages. Both faces at t are included, each with its own law. -/
def comparison (T : Installation w ι) (R : Smoothing) (j n : ℕ) (A C η δ : ℝ) :=
  let S := physicalS j
  let Q := S * carrier j
  let b := S*c.length
  ∀ s t, |t - offer s S n| ≤ 0.01*cell S n →
    ∀ u v, Oscillatory S Q A u → LowRestart S η v →
      ∃ Z Z', CarrierEstimates c S Q C δ (t/S) u v Z Z' ∧
        ∀ θ,
          (∀ a ∈ Set.Icc (-S) t, ∃ ρ,
            Reduced (waitMap x ((a+S)*c.length)) (T.install s) ρ ∧
            Resolved x R (Set.Icc (-b) (t*c.length)) S (cell S n) C δ
              (fun p => (Z θ).1 (b⁻¹ • p)) a ρ) ∧
          ∀ input ∈ allowed, ∀ a ∈ Set.Icc t (terminal s S n .second + window S n),
            ∃ ρ, Reduced ((T.openAt s t).localOutput (a-t)) input ρ ∧
              Resolved x R (Set.Icc (t*c.length) (4*b)) S (cell S n) C δ
                (fun p => (Z' θ).1 (b⁻¹ • p)) a ρ

def LinkChecks (T : Installation w ι) (s : Program) (S : ℝ) (n : ℕ) (t δ : ℝ) : Prop :=
  s.trial = .long → s.accept → ∀ r ∈ Finset.range (n+1),
    let low := if r = 0 then t else (slot s S n r).1 + (slot s S n r).2/2
    let high := if r = n then (delivery s S n).1 - (delivery s S n).2/2
      else (slot s S n (r+1)).1 - (slot s S n (r+1)).2/2
    ∀ a ∈ Set.Icc low (min high (terminal s S n .second)),
      ∃ D, Terminal T.modes (T.station r) (T.write s) true D ∧
        ErrorLE ((T.openAt s t).actual D (a-t)) (idealWord s .entry) δ allowed

def Bins (T : Installation w ι) (s : Program) (S : ℝ) (n : ℕ) (δ t a : ℝ) : Prop :=
  ∀ input ∈ allowed, ∃ ρ, Reduced ((T.openAt s t).localOutput (a-t)) input ρ ∧
    let A := w.Φ (T.modes.q (T.pilot s 7))
    let b := fun t : ℝ => ⌊(n:ℝ)^4 * t⌋
    probability ρ (A.P {q | |b (q/(n:ℝ)^12-1/2) - b (a/S)| ≤ 1}) ≥ 1-δ

def costs (T : Installation w ι) (s : Program) (j n : ℕ) (δ t : ℝ) :=
  let S := physicalS j
  let o := T.openAt s t
  let σ := o.supply.stock
  Reduced (waitMap x ((t+S)*c.length)) (T.install s) σ ∧
    installedStock x j (T.install s) δ ∧ clockRead T s S n t σ ∧ o.fails s δ ∧
    (∀ a ∈ Set.Icc (-S) t, ∃ ρ, Reduced (waitMap x ((a+S)*c.length)) (T.install s) ρ ∧
      Prices x j δ σ ρ) ∧
    ∀ input ∈ allowed, ∀ a ∈ Set.Icc t (terminal s S n .second + window S n),
      ∃ ρ, Reduced (o.localOutput (a-t)) input ρ ∧ Prices x j δ σ ρ

def letter (b : Bool) (i : Fin 2) : Letter :=
  if b then (0,⟨i.val+1,by omega⟩) else (⟨i.val+1,by omega⟩,0)

def sent (b : Bool) : Pull Qubit (Register Letter) :=
  isometryMatrix (fun i => ket (letter b i))

def success : Pull Qubit (Register (Option (Fin 2))) :=
  isometryMatrix (fun i => ket (some i))

def contactRead (s : Program) (Φ : Pull (Register Letter) (Register Report)) (ε : ℝ) :=
  ∀ b, let Ψ := sent b ∘ Φ
       if s.coherent then
         ∃ D : Channel (Register Report) (Register (Option (Fin 2))),
           ErrorLE (Ψ ∘ D.pull) success ε ∧
           ∃ V : Channel Qubit (Register (Option (Fin 2))),
             (∀ A, V.pull A = Ψ (D.pull A)) ∧ |replacementDistance V - 3/2| ≤ ε
       else (s.basis b = 0 → Distinguishes Ψ (stateAt 0) (stateAt 1) (1-ε))

def terminalTest (T : Installation w ι) (s : Program) (S : ℝ) (n : ℕ)
    (k : Use) (t a δ : ℝ) : Prop :=
  let o := T.openAt s t
  let M := supportedLabels x (Metric.ball (c.length • readPoint s S) (cell S n*c.length))
  ∃ D, Terminal T.modes (T.rails s k) (T.write s) ((s.coherent && s.writer) || k == .entry) D ∧
    Accessible M D.pull ∧ o.flags s k D (a-t) δ ∧
    ErrorLE (o.actual D (a-t)) (ideal s k) δ allowed ∧
    (s.trial = .long → s.writer → s.accept → k ≠ .entry →
      if reached s then contactRead s (o.actual D (a-t)) δ
      else RestrictedPrivacy (o.localOutput (a-t)) M δ allowed)

def Delivery (T : Installation w ι) (j n q : ℕ) (C δ : ℝ) :=
  let S := physicalS j
  Addressed T S n ∧ internals T j n q C δ ∧ ∀ s, ∀ t, |t - offer s S n| ≤ 0.01*cell S n →
    costs T s j n δ t ∧ LinkChecks T s S n t δ ∧
    (∀ a ∈ Set.Icc t (terminal s S n .second), Bins T s S n δ t a) ∧
    (∀ input ∈ allowed, ∃ ρ ν,
      Reduced ((T.openAt s t).localOutput (terminal s S n .second - t)) input ρ ∧
      Prints (T.triggers s) 0 ρ ν ∧ ν.real {r | correctTimes s S n δ (List.ofFn fun i : Fin r.1 => r.2 i)} ≥ 1-δ ∧
      ∀ D, MeasurableSet D → (T.triggers s |>.event 0 D).pull 1 ∈ T.clock s) ∧
    ∀ k, (∀ a, |a - terminal s S n k| ≤ window S n/2 → terminalTest T s S n k t a δ) ∧
    (s.trial = .long → ∀ g : Metric4, (∀ p : Four, p.1 ∈ Set.Icc (-1:ℝ) 4 → ‖p.2‖ ≤ 100 →
      ∀ i j, |g p i j - flat4 i j| ≤ S ^ (-1+δ)) →
      if s.early then Clearance g (Set.Icc (-1) 4) (offerBox s S n) (readBox s S n k) (1/8)
      else Contact g (offerBox s S n) (readBox s S n k) (1/8))

theorem sharedController {T : Installation w ι} {j n q : ℕ} {C δ : ℝ}
    (h : Delivery T j n q C δ) (s u : Program) :
    ∃ U : StockBand T.modes j δ,
      (∃ τ, demodulated U.labels U.E (T.install s) τ δ) ∧
        ∃ τ, demodulated U.labels U.E (T.install u) τ δ := by
  obtain ⟨U, _, _, _, _, _, ok⟩ := h.2.1.2
  have each (p : Program) : ∃ τ, demodulated U.labels U.E (T.install p) τ δ := by
    obtain ⟨_, _, _, _, _, _, _, _, _, τ, _, _, hτ, _⟩ := ok p
    exact ⟨τ, hτ⟩
  exact ⟨U, each s, each u⟩

end Lab

/-- One slow design, with graph orders and accuracies increasing along
the same diagonal. The comparison also allows any subpower restart size. -/
def Laboratory (w : Field x) : Prop :=
  ∃ (n q m : ℕ → ℕ) (R : Lab.Smoothing) (δ : ℕ → ℝ) (C : ℝ)
    (T : ∀ j, Lab.Installation w (Fin (m j))),
    Tendsto n atTop atTop ∧ Tendsto q atTop atTop ∧
    subpower atTop physicalS (fun j => (n j:ℝ)) 0 ∧
    0 < C ∧ Tendsto δ atTop (𝓝[>] 0) ∧
    (∀ᶠ j in atTop, 4 ∣ n j ∧ Lab.Delivery (T j) j (n j) (q j) C (δ j)) ∧
    ∀ A > (0:ℝ), ∀ η : ℕ → ℝ, Tendsto η atTop (𝓝[>] 0) →
      ∃ B > A, ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝[>] 0) ∧
        ∀ᶠ j in atTop, η j ≤ ε j ∧ Lab.comparison (T j) R j (n j) A B (η j) (ε j)

end QG.ScalarModel
