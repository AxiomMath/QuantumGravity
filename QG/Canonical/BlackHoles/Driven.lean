import QG.ScalarModel.BlackHoles.Release
import QG.Canonical.BlackHoles.Counts
import QG.Canonical.BlackHoles.GuideOffset
import QG.Canonical.BlackHoles.BodyLaunch
import QG.Canonical.BlackHoles.PortHistory
import QG.Canonical.BlackHoles.RelayBank
import QG.Canonical.AppliedControls
import QG.Canonical.BlackHoles.OldPrompt
import QG.Canonical.BlackHoles.IncidentCalibration

/-! Volume V · Driven evolution, entropy and capacity along the radiation history. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal ComplexOrder ComplexConjugate
open scoped Classical Matrix.Norms.Frobenius
namespace QG.Canonical
open QG.ScalarModel

section Page
open QG.ScalarModel.Null
namespace BH
open QG.ScalarModel.BH
variable {c : Constants} {x : Realized c} {w : Field x}
variable {J : ℝ} {a : Pair J} {F : Barrier} {f : Factors x}
variable {B : BH.System w f J F} {i : Bool} {R κ : ℝ}

open RecordTape
namespace Page
open QG.ScalarModel.BH.Page

variable (a : Pair J) (F : Barrier) (i : Bool)
def z (y : ℝ) := (max ((mf a i)^3-3*alpha F*y) 0)^((1:ℝ)/3)
def h (y : ℝ) := sigmaRate F/(2*alpha F) * ((mf a i)^2-z a F i y^2)
def capacity (y : ℝ) := 4*Real.pi*z a F i y^2
def curve (y : ℝ) := min (h a F i y) (capacity a F i y)

def pageDate := extinction a F i * (1-fraction F^(3/2:ℝ))

variable {P : Tape} {K : Hilbert}

variable (Y : Readout P)

def allCuts (R ε : ℝ) :=
  |Y.last-extinction a F i| ≤ ε ∧
  ∀ ρ : State Letters, ∃ τ, Reduced Y.record.pull ρ τ ∧
    ∀ y ∈ Set.Icc 0 Y.last, ∃ s t,
      Y.d.size τ (P.through y) s ∧ Y.d.size Y.blank (P.through y) t ∧
      |s/R^2-curve a F i y| ≤ ε ∧ |(s-t)/R^2-curve a F i y| ≤ ε

def decoded (early late γ ε : ℝ) :=
  ∀ y ∈ Set.Icc 0 Y.last,
    (γ ≤ capacity a F i y-h a F i y →
      PrivateLE (Y.bit y) early ∧ withReference (Y.bit y) 0 ε) ∧
    (γ ≤ h a F i y-capacity a F i y →
      CanDecode (Y.bit y) late ∧ withReference (Y.bit y) (2*Real.log 2) ε)

def maximum (R ε ξ : ℝ) :=
  h a F i (pageDate a F i) = capacity a F i (pageDate a F i) ∧
  ∀ ρ : State Letters, ∃ τ, Reduced Y.record.pull ρ τ ∧
    (∃ y, peak Y.d τ Y.last y 0) ∧
    ∀ y, peak Y.d τ Y.last y (ξ*R) →
      |y-pageDate a F i| ≤ ε ∧ peakRead (Y.bit y) (fraction F) ε

def pageTests (R ε ξ d γ δ : ℝ) :=
  allCuts a F i Y R ε ∧ decoded a F i Y (R^(-1+ε)) (R^(-d+ε)) γ ε ∧
    maximum a F i Y R ε ξ ∧ finalEntropy Y δ

theorem commonState (R ε : ℝ) (ok : allCuts a F i Y R ε)
    (ρ : State Letters) (u v : ℝ) (hu : u ∈ Set.Icc 0 Y.last) (hv : v ∈ Set.Icc 0 Y.last) :
    ∃ τ, Reduced Y.record.pull ρ τ ∧
      (∃ s, Y.d.size τ (P.through u) s) ∧ ∃ t, Y.d.size τ (P.through v) t := by
  obtain ⟨τ, ht, all⟩ := ok.2 ρ
  obtain ⟨s, _, hs, _⟩ := all u hu
  obtain ⟨t, _, ht', _⟩ := all v hv
  exact ⟨τ, ht, ⟨_,hs⟩, _,ht'⟩
end Page

end BH

end Page

section Levels
open QG.ScalarModel.Null
namespace BH
open QG.ScalarModel.BH
variable {c : Constants} {x : Realized c} {w : Field x}
variable {J : ℝ} {a : Pair J} {F : Barrier} {f : Factors x}
variable {B : BH.System w f J F} {i : Bool} {R κ : ℝ}

open RecordTape Page
namespace Driven
open QG.ScalarModel.BH.Driven

variable (d : Mesh)

def startLevel (B : BH.System w f J F) (i : Bool) (R : ℝ) :=
  nearest (means B i R (loadTime R)/gap d R)

end Driven

end BH

end Levels

section Admission
open QG.ScalarModel.Null
namespace BH
open QG.ScalarModel.BH
variable {c : Constants} {x : Realized c} {w : Field x}
variable {J : ℝ} {a : Pair J} {F : Barrier} {f : Factors x}
variable {B : BH.System w f J F} {i : Bool} {R κ : ℝ}

open RecordTape Page
namespace Driven
open QG.ScalarModel.BH.Driven
variable {d : Mesh} {s₀ : ℕ} {b : Radius} {p : Body.Calibration b}
variable (t : Schedule F d R s₀)

variable {A : Occupation B} {h : R ≥ A.first}
def arrival (A : Occupation B) (i : Bool) (R : ℝ) (h : R ≥ A.first) :=
  (A.cols i R h).atTime (loadTime R)

structure Load (A : Occupation B) (i : Bool) (h : R ≥ A.first) (d : Mesh)
    (s₀ : ℕ) (ε δ : ℝ) where
  rounded : s₀ = startLevel d B i R
  frame : Sides x R
  old : ℕ
  rem : ℕ
  cost : max (Real.log old) (Real.log rem) ≤ (oldEntropy B.pair F i 120+ε)*R^2
  O : Iso (Dits old) frame.O
  P : Iso (Dits rem) frame.Z
  prior : ℕ → frame.Z.E
  order : orderBasis P prior
  H : Hilbert
  split : Split (Dits old) (Dits rem) H
  place : Iso H x.H
  physical : ∀ u v, place (split.pair u v) = x.J (frame.divide.pair (O u) (P v))
  ψ : Iso Letters H
  approach : graphDistance x (arrival A i R h) (place.comp ψ) δ
  weight : ∀ v y, ‖v‖ = 1 → ‖y‖ = 1 →
    (ev (ψ v) (split.right.pull (QG.ScalarModel.outer y y))).re ≤ Real.exp ((ε-oldEntropy B.pair F i 120)*R^2)
  cell : Fin rem → ℝ
  τ : ℝ
  widths : τ ∈ Set.Ioc (0:ℝ) (1/2048) ∧
    ∀ v, ‖v‖ = 1 →
      (∑ j : Fin rem, (cell j-massLevel d R s₀)^2 * (ev (ψ v) (split.right.pull (diag j))).re) ≤ R^(2*ε)
  incomingPrice : Spectrum frame.Z
  W : Iso (Dits rem) (Level d R s₀)

variable {ε δ : ℝ} (L : Load A i h d s₀ ε δ)
def Load.phaseAt (ρ : ℝ) : Op (Dits L.rem) :=
  ∑ j : Fin L.rem, cis (ρ*(L.cell j-massLevel d R s₀)) • diag j

def Load.coeff (v : Letters.E) (a : Fin L.old) (r : Fin (D d R s₀)) (ρ : ℝ) :=
  ∑ j : Fin L.rem, ⟪ket r, L.W (L.phaseAt ρ (ket j))⟫_ℂ *
    ⟪L.split.pair (ket a) (ket j),L.ψ v⟫_ℂ

def Load.amplitudes (z : Draw t) (v : Letters.E) (a : Fin L.old)
    (π : Path t) (r : ℕ) (ρ : ℝ) :=
  ∑ j : Fin (D d R s₀), amplitude t z π j.val r * L.coeff v a j ρ

def cellTest (M : Body.Assignment f p) (C : ℝ) :=
  let width := C*R^(-5/3+2*L.τ)
  (∀ j : Fin L.rem,
    let band := Set.Icc (L.cell j-width) (L.cell j+width)
    L.incomingPrice.P band (L.P (ket j)) = L.P (ket j) ∧ ∀ v,
      let y := L.frame.divide.pair (L.O v) (L.P (ket j))
      M.P true y = y ∧
      y ∈ QG.Canonical.BodyLaunch.spectralSection p x R M.first band) ∧
  ∀ v : L.H.E,
    let y := x.J.symm (L.place v)
    let Z₀ := ∑ j : Fin L.rem, L.cell j • diag j
    ∃ f₀ d₀, Graph M.table.operator y f₀ ∧
      Graph (B.prices.travelling R).operator y d₀ ∧
      ‖f₀-d₀-x.J.symm (L.place (L.split.right.pull Z₀ v))‖ ≤ width*‖v‖
end Driven

end BH

end Admission

section Guides
open QG.ScalarModel.Null
namespace BH
open QG.ScalarModel.BH
variable {c : Constants} {x : Realized c} {w : Field x}
variable {J : ℝ} {a : Pair J} {F : Barrier} {f : Factors x}
variable {B : BH.System w f J F} {i : Bool} {R κ : ℝ}

open RecordTape Page
namespace Driven
open QG.ScalarModel.BH.Driven
variable {d : Mesh} {s₀ : ℕ} {b : Radius} {p : Body.Calibration b}
variable (t : Schedule F d R s₀)

variable {t} {L : Route t} {P : Tape} (D : Receiver t L P)

variable {A : Occupation B} {h : R ≥ A.first} {ε δ : ℝ} (a : Load A i h d s₀ ε δ)
structure GuideComparison (a : Load A i h d s₀ ε δ) (D : Receiver t L P)
    (z : Draw t) where
  K : Hilbert
  Y : Hilbert
  divide : Split P.H K Y
  env : ℕ → ℕ → K.E
  leftOver : ∀ s ≤ s₀, ∀ j < Driven.D d R s, ∀ u ≤ s₀, ∀ k < Driven.D d R u,
    ⟪env s j,env u k⟫_ℂ = if (s,j) = (u,k) then 1 else 0
  oldInput : Iso (Dits a.old) (QG.Canonical.BodyLaunch.OldRegister D)
  guide : Path t → Iso (Dits a.old) P.H
  oldCoefficients : ∀ π v b, ⟪ket b,guide π v⟫_ℂ =
    if letter D π b then ⟪ket (QG.Canonical.BodyLaunch.oldPart D b),oldInput v⟫_ℂ else 0
  old : ∀ π τ v w (T : Op P.H), ⟪guide π v,T (guide π w)⟫_ℂ =
    ⟪guide τ v,T (guide τ w)⟫_ℂ ∨ T ∉ P.algebra D.old
  counts : ∀ π v x, ¬letter D π x → ⟪ket x,guide π v⟫_ℂ = 0
  offsetGuide : ℝ → Path t → Iso (Dits a.old) P.H
  offsetColumns : QG.Canonical.GuideOffset.Columns D (Dits a.old) guide offsetGuide
  transfer : ℝ → Iso Letters Y
  coherent : ∀ ρ v, transfer ρ v =
    ∑ π : Path t,
      let s := prior t π (t.slots*t.rounds)
      ∑ j ∈ Finset.range (Driven.D d R s), ∑ r : Fin a.old,
        a.amplitudes t z v r π j ρ • divide.pair (offsetGuide ρ π (ket r)) (env s j)

variable {a D} {z : Draw t} (I : GuideComparison a D z)
def GuideComparison.read (ρ : ℝ) := isometry (I.transfer ρ) ∘ I.divide.left.pull
def offsetAverage (ξ : Dial R) (A : Pull Letters P.H) :=
  IsChannel A ∧ ∀ u v X, ⟪u,A X v⟫_ℂ =
    ∫ ρ, (ξ.bump (ρ/width R))^2/width R * ⟪u,I.read ρ X v⟫_ℂ

variable {E : Base x d R} {Y : Engine E} (G : Lines Y D)

end Driven

end BH

end Guides

section Drive
open QG.ScalarModel.Null
namespace BH
open QG.ScalarModel.BH
variable {c : Constants} {x : Realized c} {w : Field x}
variable {J : ℝ} {a : Pair J} {F : Barrier} {f : Factors x}
variable {B : BH.System w f J F} {i : Bool} {R κ : ℝ}

open RecordTape Page
namespace Driven
open QG.ScalarModel.BH.Driven
variable {d : Mesh} {s₀ : ℕ} {b : Radius} {p : Body.Calibration b}
variable (t : Schedule F d R s₀)

variable {t} {L : Route t} {P : Tape} {D : Receiver t L P}
variable {E : Base x d R} {Y : Engine E} {z : Draw t} {M : Body.Assignment f p}
variable {A : Occupation B} {h : R ≥ A.first} {ε δ C : ℝ}

variable {K : Hilbert} (g : Pulse K)

variable (G : Housing M d R s₀ C δ) (T : Ports E t)

variable (a : Load A i h d s₀ ε δ)
structure rowPulse (g : Pulse E.kit.H) where
  first : g.first = loadTime R
  last : g.last = loadTime R+R^(-7/8:ℝ)
  oldVacuum : a.frame.O.E
  bodyVacuum : a.frame.Z.E
  vacuum : ‖oldVacuum‖ = 1 ∧ ‖bodyVacuum‖ = 1 ∧
    a.frame.divide.pair oldVacuum bodyVacuum = x.o
  body : Iso (Dits a.rem) a.frame.Z
  travelling : Spectrum a.frame.O
  oldFree : ∀ b u v, (B.prices.travelling R).bounded (forward 1 b) (a.frame.divide.pair u v) =
    a.frame.divide.pair (travelling.bounded (forward 1 b) u) v
  binding : Spectrum a.frame.Z
  incomingBinding : ∀ u v, ∃ f₀ d₀,
    Graph a.incomingPrice.operator (a.P v) f₀ ∧
    Graph travelling.operator (a.O u) d₀ ∧
    Graph M.table.operator (a.frame.divide.pair (a.O u) (a.P v))
      (a.frame.divide.pair (a.O u) f₀ + a.frame.divide.pair d₀ (a.P v))
  outgoingBinding : ∀ u v, ∃ f₀ d₀,
    let y := a.frame.divide.pair (a.O u) (body v)
    M.P false y = y ∧ Graph binding.operator (body v) f₀ ∧
    Graph travelling.operator (a.O u) d₀ ∧
    Graph M.table.operator y
      (a.frame.divide.pair (a.O u) f₀ + a.frame.divide.pair d₀ (body v))
  bodyAt : ℝ → ℝ → (Dits a.rem).E → a.frame.Z.E
  phase : ∀ q ρ v, bodyAt q ρ v = binding.bounded (forward 1 (q-loadTime R))
    (body (a.phaseAt ρ v))
  entryPhase : ℂ
  housed : ∀ v,
    ‖a.frame.divide.pair oldVacuum (binding.bounded (forward 1 2) (body v)) -
      entryPhase • G.V s₀ (a.W v) x.o‖ ≤ δ*‖v‖
  entering : ℝ → ℝ → Iso a.H x.H
  leaving : ℝ → ℝ → Iso a.H x.H
  enteringAction : ∀ q ρ u v, entering q ρ (a.split.pair u v) =
    x.J (a.frame.divide.pair
      (travelling.bounded (forward 1 (q-ρ-loadTime R)) (a.O u))
      (a.incomingPrice.bounded (forward 1 (q-loadTime R)) (a.P (a.phaseAt ρ v))))
  leavingAction : ∀ q ρ u v, leaving q ρ (a.split.pair u v) =
    x.J (a.frame.divide.pair
      (travelling.bounded (forward 1 (q-ρ-loadTime R)) (a.O u)) (bodyAt q ρ v))
  compact : QG.Canonical.BodyLaunch.CompactBody w (inside x (within B b i R (loadTime R)))
  capPrice : (compact.cap : ℝ) ≤ C*R^C
  nonvac : Op x.H
  nonvacuum : Body.project nonvac ∧ nonvac x.o = 0
  exchange : ℝ → Op x.H
  positive : ∀ q, 0 ≤ QG.Canonical.BodyLaunch.exchangeGenerator nonvac (exchange q) ∧
    QG.Canonical.BodyLaunch.exchangeGenerator nonvac (exchange q) ≤ 2
  action : ∀ q ∈ Set.Icc g.first g.last, ∀ ρ ∈ Set.Icc (-width R) (width R), ∀ v,
    let u := entering q ρ v
    let y := leaving q ρ v
    nonvac u = u ∧ nonvac y = y ∧
      exchange q u = y ∧ (exchange q).adjoint y = u ∧
      exchange q y = 0 ∧ (exchange q).adjoint u = 0
  compress : ∀ q ∈ Set.Icc g.first g.last, ∀ ρ ∈ Set.Icc (-width R) (width R), ∀ v,
    let ideal := QG.Canonical.BodyLaunch.exchangeGenerator nonvac (exchange q)
    let u := entering q ρ v
    let y := leaving q ρ v
    ‖compact.generator q u - ideal u‖ + ‖compact.generator q y - ideal y‖ ≤ δ * ‖v‖
  drives : ∀ q, g.op q = (Real.pi / 2 * g.shape q) •
    QG.Canonical.BodyLaunch.liftField E (compact.generator q)
  apparatusPhase : ℝ → ℂ
  unitPhase : ∀ t, ‖apparatusPhase t‖ = 1
  residual : ∀ ρ ∈ Set.Icc (-width R) (width R), ∀ v, ‖v‖ ≤ 1 →
    let I := Set.Icc (g.first-ρ) (g.last-ρ)
    let path := fun t =>
      let q := t + ρ
      let θ := QG.Canonical.BodyLaunch.physicalArc g q
      let u := E.kit.free (c.length * (t-loadTime R)) (E.install (arrival A i R h v))
      let y := (apparatusPhase t * cis (ρ*massLevel d R s₀)) •
        E.install (leaving q ρ (a.ψ v))
      cis (-θ) • (Real.cos θ • u + Real.sin θ • y)
    ∀ t ∈ I, ∃ e, ‖e‖ ≤ C * R^(7/8:ℝ) * R^(-17/8+ε) ∧
      HasDerivWithinAt (fun t => E.kit.free (c.length * (loadTime R - t)) (path t))
        ((-Complex.I) • E.kit.free (c.length * (loadTime R-t)) (g.op (t+ρ) (path t)) + e) I t

structure Instructions (a : Load A i h d s₀ ε δ) (z : Draw t) (Y : Engine E)
    (G : Housing M d R s₀ C δ) (L : Route t) where
  ports : Ports E t
  portBank : PortBank ports
  housing : HousingTensor G
  armed : Op E.kit.H
  armedProjection : ArmingProjection portBank armed
  move : Pulse E.kit.H
  guides : Pulse E.kit.H
  arm : Pulse E.kit.H
  reset : Pulse E.kit.H
  mix : t.Port → Pulse E.kit.H
  emit : t.Port → Pulse E.kit.H
  chain : t.Port → Fin (relays d R) → Pulse E.kit.H
  launch : t.Port → Pulse E.kit.H
  read : t.Port → Pulse E.kit.H
  row : rowPulse G a move
  begin : guides.window (loadTime R+1) (loadTime R+2)
  blankReceipt : ∀ q ∈ Set.Icc guides.first guides.last,
    ‖guides.applied q (E.install x.o) - E.install x.o‖ ≤ δ
  armingWindow : arm.window (loadTime R+2) (loadTime R+3) ∧ arm.last ≤ reset.first
  arming : JointColumn.applied housing portBank arm JointColumn.armedVector δ
  armingLog : AppliedControls.LogTracks housing portBank arm JointColumn.armedVector δ
  timing : ∀ u,
    let start := t.date u - τ₀ d*R/t.slots
    (mix u).window start (emit u).first ∧ (emit u).last = t.date u ∧
    (∀ j, (chain u j).window (t.date u) (portTime t u)) ∧
    (launch u).last = portTime t u ∧ (read u).last = L.recv u ∧ L.recv u ≤ reset.first
  contact : ∀ u,
    JointColumn.applied housing portBank (mix u) (JointColumn.mixed u z) δ ∧
    JointColumn.applied housing portBank (emit u) (JointColumn.emitted u z) δ
  contactLog : ∀ u,
    AppliedControls.LogTracks housing portBank (mix u) (JointColumn.mixed u z) δ ×
    AppliedControls.LogTracks housing portBank (emit u) (JointColumn.emitted u z) δ
  final : JointColumn.applied housing portBank reset JointColumn.returned δ ∧ reset.last ≤ Y.stop
  finalLog : AppliedControls.LogTracks housing portBank reset JointColumn.returned δ
  loanPart : ℝ → Op E.kit.H
  installedPin : InstalledPin housing portBank reset Y.stop loanPart
  opticalPart : ℝ → Op E.kit.H
  opticalControl : ∀ q, 0 ≤ opticalPart q ∧ opticalPart q = armed * opticalPart q * armed ∧
    ‖opticalPart q‖ ≤ C*⌈loan d.ζ R⌉₊*bandwidth R
  correction : ℝ → Op E.kit.H
  correctionParts : ∀ q, correction q = loanPart q + opticalPart q
  size : ∀ q, 0 ≤ correction q ∧
    ‖correction q‖ ≤ C*(loan d.ζ R^(-3/2:ℝ)+⌈loan d.ζ R⌉₊*bandwidth R)
  commands : ∀ q, Y.schedule q =
    move.op q + guides.op q + arm.op q + reset.op q + correction q +
      ∑ u, ((mix u).op q + (emit u).op q + (launch u).op q + (read u).op q + ∑ j, (chain u j).op q)
end Driven

end BH

end Drive

section Relays
open QG.ScalarModel.Null
namespace BH
open QG.ScalarModel.BH
variable {c : Constants} {x : Realized c} {w : Field x}
variable {J : ℝ} {a : Pair J} {F : Barrier} {f : Factors x}
variable {B : BH.System w f J F} {i : Bool} {R κ : ℝ}

open RecordTape Page
namespace Driven
open QG.ScalarModel.BH.Driven
variable {d : Mesh} {s₀ : ℕ} {b : Radius} {p : Body.Calibration b}
variable {t : Schedule F d R s₀} {L : Route t} {P : Tape} {D : Receiver t L P}
variable {E : Base x d R} {Y : Engine E} {z : Draw t} {M : Body.Assignment f p}
variable {A : Occupation B} {h : R ≥ A.first} {ε δ C : ℝ} {a : Load A i h d s₀ ε δ}
variable {G : Housing M d R s₀ C δ}

structure Relay (I : Instructions a z Y G L) (U : Lines Y D) where
  rail : t.Port → ℕ → ℕ → E.internal.E
  port : ∀ u n, rail u 0 n = I.ports.W u true true n
  price : ∀ u j, j ≤ relays d R → ∀ n : ℕ, n ≤ ⌊R^6⌋₊ →
    ‖rail u j n‖ = 1 ∧ E.charges.P {loan d.ζ R+n*Driven.price t u} (rail u j n) = rail u j n
  push : ∀ u j, ∀ q ∈ Set.Icc (I.chain u j).first (I.chain u j).last,
    ∀ n ≤ ⌊R^6⌋₊,
    let v := fun m => embed E x.o (rail u m n)
    ‖(I.chain u j).applied q (v j.val)-v (j.val+1)‖ ≤ δ
  send : ∀ u, ∀ q ∈ Set.Icc (I.launch u).first (I.launch u).last, ∃ f,
    apertureWave L u q 1 f ∧ ∀ n ≤ ⌈loan d.ζ R⌉₊, ∃ v,
    nWave x B.H (t.lineAt u) f n v ∧
    let V := fun j => rail u (relays d R) j
    ∃ k : ℂ, ‖k‖ = 1 ∧ ‖(I.launch u).applied q (embed E x.o (V n))-k • embed E v (V 0)‖ ≤ δ
  counter : Spectrum U.other
  blank : U.other.E
  none : ‖blank‖ = 1 ∧ counter.P {0} blank = blank
  digit : ℕ → U.other.E
  range : ∀ l ≤ s₀, ‖digit l‖ = 1 ∧ counter.P {(l:ℝ)} (digit l) = digit l
  guide : t.Port → ℝ → ℕ → U.guides.E
  joint : RelayBank.Contract B.H I.portBank U I.chain I.launch I.read I.opticalPart
    rail counter blank digit guide C δ
  counts : ∀ u q n, ‖guide u q n‖ = 1 ∧ (U.number u).P {(n:ℝ)} (guide u q n) = guide u q n
  axes : ∀ u q (c : ℂ), HasSum
    (fun n : ℕ => (c^n / Real.sqrt n.factorial) • guide u q n)
    (Real.exp (‖c‖^2/2) • U.modes u (c • detuned L u q 0) (guide u q 0))
  arrive : ∀ u, ∀ q ∈ Set.Icc (I.read u).first (I.read u).last, ∃ f,
    apertureWave L u q 4 f ∧
    ∀ l k : ℕ, l+k ≤ ⌈loan d.ζ R⌉₊ → ∀ m ≤ s₀, ∃ v w,
      let r := receive (t.freq u) s₀ ⌈loan d.ζ R⌉₊ (l,k,m)
      nWave x B.H (t.lineAt u) f l v ∧ nWave x B.H (t.lineAt u) f r.1 w ∧
        let enc := fun y a b => embed E y (U.system.pair (guide u q a) (digit b))
        ∃ c : ℂ, ‖c‖ = 1 ∧
          ‖(I.read u).applied q (enc v k m)-c • enc w r.2.1 r.2.2‖ ≤ δ
  adjust : ∀ u, ∀ q ∈ Set.Icc (portTime t u) (L.recv u), ∀ v w,
    optical L q v w →
    ∃ y z, nWave x B.H (t.lineAt u) (L.light.V v) 1 y ∧
      nWave x B.H (t.lineAt u) (L.light.V w) 1 z ∧
      ∃ g ∈ Set.Icc (0:ℝ) (C*⌈loan d.ζ R⌉₊*bandwidth R),
        let a := fun x => embed E x (rail u (relays d R) 0)
        ‖I.correction q (a y)-(a z+g • a y)‖ ≤ δ*‖v‖
end Driven

end BH

end Relays

section Run
open QG.ScalarModel.Null
namespace BH
open QG.ScalarModel.BH
variable {c : Constants} {x : Realized c} {w : Field x}
variable {J : ℝ} {a : Pair J} {F : Barrier} {f : Factors x}
variable {B : BH.System w f J F} {i : Bool} {R κ : ℝ}

open RecordTape Page
namespace Driven
open QG.ScalarModel.BH.Driven
variable {d : Mesh} {s₀ : ℕ} {b : Radius} {p : Body.Calibration b}
variable {t : Schedule F d R s₀} {L : Route t} {P : Tape} {D : Receiver t L P}
variable {E : Base x d R} {Y : Engine E} {z : Draw t} {M : Body.Assignment f p}
variable {A : Occupation B} {h : R ≥ A.first} {ε δ C : ℝ} {a : Load A i h d s₀ ε δ}
variable {G : Housing M d R s₀ C δ}

structure Plan (M : Body.Assignment f p) (A : Occupation B) (i : Bool)
    (h : R ≥ A.first) (d : Mesh) (ε C δ : ℝ) where
  start : ℕ
  load : Load A i h d start ε δ
  cell : cellTest load M C
  level : Housing M d R start C δ
  housing : HousingTensor level
  binding : Spectrum load.frame.Z
  body : Iso (Dits load.rem) load.frame.Z
  entryPhase : ℂ
  entryPhaseUnit : ‖entryPhase‖ = 1
  admissionLoan : loan d.ζ R < massLevel d R start
  timing : Schedule F d R start
  ends : timing.duration ≤ C*d.θ^3+ε
  route : Route timing
  tape : Tape
  radiation : Receiver timing route tape
  dial : Dial R
  shellScale : ℝ
  oldTrain : Train B i b 120 R shellScale
  oldMesh : oldTrain.cells.margin ≤ ε ∧ oldTrain.cells.mesh ≤ ε
  oldList : QG.Canonical.BodyLaunch.OldList (c := c) radiation oldTrain.tape oldTrain.wave
  base : Base x d R
  bank : AppliedControls.Bank base timing
  stop : ℝ
  costs : base.frame.p ∈ Set.Icc (1+Real.log (1+Real.log R)) (R^ε) ∧ base.frame.D ≤ R^C

variable (Q : Plan M A i h d ε C δ)
abbrev Plan.Settings := Draw Q.timing
def Plan.incoming (_Q : Plan M A i h d ε C δ) := (A.cols i R h).enter

structure Run (Q : Plan M A i h d ε C δ) (z : Q.Settings) where
  engine : Engine Q.base
  prescribed : engine.dial = Q.dial
  sameStop : engine.stop = Q.stop
  commands : Instructions Q.load z engine Q.level Q.route
  sameHousing : commands.housing = Q.housing
  sameBinding : commands.row.binding = Q.binding
  sameBody : commands.row.body = Q.body
  sameEntryPhase : commands.row.entryPhase = Q.entryPhase
  samePorts : commands.ports = Q.bank.ports
  sameBank : (samePorts ▸ commands.portBank) = Q.bank.portBank
  fixedArmed : commands.armed = Q.bank.armed
  fixedBody : commands.move = Q.bank.move ∧ commands.guides = Q.bank.guides ∧
    commands.arm = Q.bank.arm ∧ commands.reset = Q.bank.reset
  localWords : ∀ u, commands.mix u = Q.bank.mix u (z u) ∧
    commands.emit u = Q.bank.emit u (z u)
  fixedFlight : commands.chain = Q.bank.chain ∧ commands.launch = Q.bank.launch ∧
    commands.read = Q.bank.read
  fixedCorrection : commands.loanPart = Q.bank.loan ∧ commands.opticalPart = Q.bank.optical
  poseSchedule : Q.bank.pose.lifted engine.schedule
  bodyAccess :
    let U := inside x (within B b i R (loadTime R))
    Q.bank.pose.compact U commands.move.op ∧ Q.bank.pose.compact U commands.arm.op ∧
      Q.bank.pose.compact U commands.reset.op ∧ Q.bank.pose.compact U commands.loanPart ∧
      ∀ u, Q.bank.pose.compact U (commands.mix u).op ∧ Q.bank.pose.compact U (commands.emit u).op
  flightAccess :
    let aperture := fun y : ℝ => supportedLabels x
      {p | (y-0.3)*Lw d R*c.length ≤ ‖p‖ ∧ ‖p‖ ≤ (y+0.3)*Lw d R*c.length}
    (∀ u, Q.bank.pose.compact (aperture 1) (commands.launch u).op ∧
      Q.bank.pose.compact (aperture 4) (commands.read u).op) ∧
    Q.bank.pose.compact
      (supportedLabels x {p | Lw d R*c.length/4 ≤ ‖p‖ ∧ ‖p‖ ≤ 8*Lw d R*c.length})
      commands.opticalPart
  line : Lines engine Q.radiation
  fullRead : QG.Canonical.GuideOffset.FullRead line
  pulses : Relay commands line
  active : Spectrum engine.H
  measuring : activeReading engine Q.level active
  read : Readout Q.tape
  sameBit : read.qubit = (A.cols i R h).lift
  sameEnd : read.last = engine.stop/R^3
  field : ∀ X, read.record.pull X = line.reached Q.incoming engine.stop X
  armedBlank : ∀ X, read.blank.read X = ev (engine.atTime engine.stop x.o) (line.deliver engine.stop X)
  inverse : GuideComparison Q.load Q.radiation z
  oldReceipt : QG.Canonical.BodyLaunch.OldReceipt line fullRead Q.oldList Q.load.frame Q.load.O
    inverse.oldInput commands.guides (B.prices.travelling R) Q.load.split commands.row.bodyAt Q.shellScale ε δ
  sameOldVacuum : oldReceipt.empty = commands.row.oldVacuum
  sharedOldPrice : oldReceipt.oldPrice = commands.row.travelling
  receiptBlank : oldReceipt.vacuum = pulses.blank
  jointRead : QG.Canonical.BodyLaunch.JointRead line fullRead Q.oldList.axis oldReceipt.modes
  occupiedRead : QG.Canonical.BodyLaunch.OccupiedRead line oldReceipt.guideCount oldReceipt.cap
    pulses.counter read.d
  initialCount : ∀ a : x.H.E, (a ∈ Set.range Q.incoming ∨ a = x.o) →
    ∀ s, engine.stock (RelayBank.conserved line pulses.counter s) (engine.start a) = engine.start a
  oldGuard : ∀ q ≥ loadTime R+2, ∀ a : x.H.E, (a ∈ Set.range Q.incoming ∨ a = x.o) →
    engine.stock (line.system.left.pull (oldReceipt.guideCount.P (Set.Iic (oldReceipt.cap : ℝ))))
      (engine.atTime q a) = engine.atTime q a
  gridEntry : ℝ → ℝ → Iso (Dits Q.load.rem) (Level d R Q.start)
  gridCoordinates : ∀ q ρ v,
    gridEntry q ρ v = (Q.entryPhase * forward 1 (q-(loadTime R+2)) (massLevel d R Q.start)) •
      Q.load.W (Q.load.phaseAt ρ v)
  gridAction : ∀ ρ ∈ Set.Icc (-width R) (width R), ∀ v,
    ‖Q.load.frame.divide.pair oldReceipt.empty (commands.row.bodyAt (loadTime R+2) ρ v) -
      Q.level.V Q.start (gridEntry (loadTime R+2) ρ v) x.o‖ ≤ δ*‖v‖

variable {Q} {r : Q.Settings} (V : Run Q r)
def Run.oldStock (q : ℝ) (u : (Dits Q.load.old).E) :
    V.commands.portBank.spectators.E :=
  let registers := V.pulses.joint.registers
  registers.slots.V 0 (registers.split.pair (V.oldReceipt.memory q (V.inverse.oldInput u)) registers.aux)

theorem Run.oldStockAction (q : ℝ) (u : (Dits Q.load.old).E) :
    V.commands.portBank.sector false true 0 (V.oldStock q u) =
      V.line.system.pair (V.oldReceipt.memory q (V.inverse.oldInput u)) V.oldReceipt.vacuum := by
  let registers := V.pulses.joint.registers
  have hs : V.oldReceipt.vacuum = registers.other false true 0 0 registers.aux :=
    V.receiptBlank.trans (V.pulses.joint.initial.trans (registers.digits 0))
  unfold Run.oldStock
  rw [registers.same, hs]

/-- The exact old-register input of this run, on the same product
as the admission cell test. -/
def Run.productAdmission (product : MovingProduct.Product M) : Prop :=
  ∀ j u, product.onCell (Q.load.cell j)
    (Q.load.frame.divide.pair (V.oldReceipt.fieldCode (V.inverse.oldInput u)) (Q.load.P (ket j)))

theorem Run.admissionCell {product : MovingProduct.Product M}
    (h : V.productAdmission product) (j : Fin Q.load.rem) (u : (Dits Q.load.old).E) :
    product.onCell (Q.load.cell j) (Q.load.frame.divide.pair (Q.load.O u) (Q.load.P (ket j))) := by
  have he := congrArg (fun U : Iso (Dits Q.load.old) Q.load.frame.O => U u) V.oldReceipt.incoming
  exact he ▸ h j u

def Run.state (u : Letters.E) (t : ℝ) := V.engine.atTime t (Q.incoming u)
def Run.occupiedLabels (B : Q.tape.Part) :=
  V.occupiedRead.labels B

def Run.occupiedEffect (B : Q.tape.Part) : Op Q.tape.H :=
  QG.Canonical.BodyLaunch.occupiedEffect V.occupiedRead.coords B (V.occupiedLabels B)

theorem Run.occupiedRank (B : Q.tape.Part) :
    (V.occupiedLabels B).card ≤ (B.card + (V.oldReceipt.cap+Q.start)).choose
      (V.oldReceipt.cap+Q.start) + (V.occupiedRead.flags B).card :=
  (Finset.card_le_card (V.occupiedRead.budget B)).trans
    (QG.Canonical.BodyLaunch.occupied_card B _ _)

theorem Run.occupiedDimension (B : Q.tape.Part) :
    Module.finrank ℂ
      (QG.Canonical.BodyLaunch.occupiedProjection (V.occupiedLabels B)).toLinearMap.range ≤
      (B.card + (V.oldReceipt.cap+Q.start)).choose (V.oldReceipt.cap+Q.start) +
        (V.occupiedRead.flags B).card := by
  rw [QG.Canonical.BodyLaunch.occupiedProjection_rank]
  exact V.occupiedRank B

theorem Run.occupiedAt (q : ℝ) (hq : loadTime R+2 ≤ q)
    (B : Q.tape.Part) (hB : B ⊆ QG.Canonical.GuideOffset.completed Q.radiation q ∪ Q.radiation.old)
    (a : x.H.E) (ha : a ∈ Set.range Q.incoming ∨ a = x.o) :
    V.line.deliver q (V.occupiedEffect B) (V.engine.atTime q a) = V.engine.atTime q a :=
  V.occupiedRead.routing q hq B hB _ (V.oldGuard q hq a ha)
    (V.occupiedRead.wholeCounts _ (QG.Canonical.BodyLaunch.conserved_atTime V.line V.pulses.counter
      V.pulses.joint.conservedCount a (V.initialCount a ha) q))

theorem Run.finalCompleted :
    (Finset.univ : Q.tape.Part) ⊆ QG.Canonical.GuideOffset.completed Q.radiation V.engine.stop ∪
      Q.radiation.old := by
  intro j _
  by_cases hj : j ∈ Q.radiation.old
  · exact Finset.mem_union_right _ hj
  have hFresh : j ∈ Set.range (Function.uncurry Q.radiation.fresh) := by
    by_contra hn
    exact hj ((Set.ext_iff.mp Q.radiation.split j).mpr hn)
  obtain ⟨⟨u,m⟩, hm⟩ := hFresh
  have hDate : Q.route.recv u ≤ V.engine.stop :=
    (V.commands.timing u).2.2.2.2.2.trans
      (V.commands.reset.inside.le.trans V.commands.final.2)
  exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, hDate, m, hm⟩)

theorem Run.finalOccupied (B : Q.tape.Part) (a : x.H.E) (ha : a ∈ Set.range Q.incoming ∨ a = x.o) :
    V.line.deliver V.engine.stop (V.occupiedEffect B) (V.engine.atTime V.engine.stop a) =
      V.engine.atTime V.engine.stop a :=
  V.occupiedAt V.engine.stop (by linarith [V.engine.after.1]) B
    (fun j _ => V.finalCompleted (Finset.mem_univ j)) a ha

theorem Run.recordOccupied (B : Q.tape.Part) :
    V.read.record.pull (V.occupiedEffect B) = 1 := by
  rw [V.field]
  apply ContinuousLinearMap.ext
  intro u
  let I := (V.engine.atTime V.engine.stop).comp Q.incoming
  change I.toContinuousLinearMap.adjoint
    (V.line.deliver V.engine.stop (V.occupiedEffect B) (I u)) = (1 : Op Letters) u
  rw [show V.line.deliver V.engine.stop (V.occupiedEffect B) (I u) = I u from
    V.finalOccupied B (Q.incoming u) (.inl ⟨u, rfl⟩)]
  exact congrArg (fun A : Op Letters => A u) I.adjoint_comp_self

theorem Run.blankOccupied (B : Q.tape.Part) :
    V.read.blank.read (V.occupiedEffect B) = 1 := by
  rw [V.armedBlank, ev, V.finalOccupied B x.o (.inr rfl), LinearIsometry.inner_map_map]
  exact x.D.S.normalized

def Run.charge (ε : ℝ) :=
  let U := V.engine
  clockTests U Q.incoming ε C ∧ U.dial.T ≤ R^C ∧
    log2 (V.occupiedLabels Finset.univ).card ≤ R^(2+ε) ∧
    (Q.tape.n : ℝ) ≤ C * R^C ∧
    (∀ u, |Q.route.recv u - Q.timing.date u| ≤ ε*R^3) ∧
    QG.Canonical.GuideOffset.Window Q.radiation ε ∧
    ∃ avg, offsetAverage V.inverse U.dial avg ∧
      ErrorLE V.read.record.pull avg (R^(-17/8+ε)) ∧
      ErrorLE V.read.record.pull (V.inverse.read 0) (R^(-15/8+ε)) ∧
      ∀ y ∈ Set.Icc 0 V.read.last,
        let q := ageAt (L := Q.route) y + 2*width R
        let part := V.read.d.past y
        q ≤ U.stop ∧ ErrorLE (V.read.record.pull ∘ part)
          (V.line.reached Q.incoming q ∘ part) (R^(-17/8+ε))

def Run.readings (ε : ℝ) :=
  ∀ u, ‖u‖ = 1 →
    let v := Q.incoming u
    let f := fun q => Page.z B.pair F i (q/R^3)
    (∀ q ∈ Set.Icc (startTime B R) (loadTime R),
      rms B.prices.hard (ordinary x (elapsed x q v))
        (R*f q + S_hold B.wave (labels B i R) q) (ε*R)) ∧
    (∀ q ∈ Set.Icc (loadTime R+2) V.engine.stop,
      rms V.active (V.state u q) (R*f q) (ε*R) ∧ V.line.priceAt q v (R*(1-f q)) (ε*R)) ∧
    (∀ q ∈ Set.Icc (loadTime R+R^(-7/8:ℝ)+2*width R) (loadTime R+2+2*width R),
      ∃ P, Body.pressureEffect B i true R ε P ∧
        (ev (V.state u q) (V.engine.field P)).re ≤ R^(-17/4+ε)) ∧
    1-R^(-17/4+ε) ≤ (ev (V.state u V.engine.stop)
      (V.engine.field (QG.ScalarModel.outer x.o x.o))).re

def Run.success (ε ξ γ : ℝ) :=
  V.charge ε ∧ V.readings ε ∧ pageTests B.pair F i V.read R ε ξ (15/8) γ (R^(-15/8+ε))

theorem reachedPrefix (y : ℝ) (X : Op (V.read.d.H (Q.tape.through y))) :
    (V.read.record.pull ∘ V.read.d.past y) X =
      V.line.reached Q.incoming V.engine.stop (V.read.d.past y X) := V.field _
end Driven

end BH

end Run

section Release
open QG.ScalarModel.Null
namespace BH
open QG.ScalarModel.BH
variable {c : Constants} {x : Realized c} {w : Field x}
variable {J : ℝ} {a : Pair J} {F : Barrier} {f : Factors x}
variable {B : BH.System w f J F} {i : Bool} {R κ : ℝ}

open RecordTape Page
namespace Driven
open QG.ScalarModel.BH.Driven
variable {d : Mesh} {s₀ : ℕ} {b : Radius} {p : Body.Calibration b}
variable {t : Schedule F d R s₀} {L : Route t} {P : Tape} {D : Receiver t L P}
variable {E : Base x d R} {Y : Engine E} {z : Draw t} {M : Body.Assignment f p}
variable {A : Occupation B} {h : R ≥ A.first} {ε δ C : ℝ} {a : Load A i h d s₀ ε δ}
variable {G : Housing M d R s₀ C δ}

abbrev JointPlans (M : Body.Assignment f p) (A : Occupation B) (h : R ≥ A.first)
    (d : Mesh) (ε C δ : ℝ) :=
  ∀ i, Plan M A i h d ε C δ

variable (Q : JointPlans M A h d ε C δ)
abbrev Settings := ∀ i, (Q i).Settings

/-- Choose a positive loss margin for each output tolerance before any
finite design or random setting. One clock and access bound works throughout. -/
structure Refinement where
  bound : ℝ
  large : 1 < bound
  delayDensity : ℝ → ℝ
  delayUnit : smoothDensity delayDensity 0 1
  margin : ℕ → ℝ
  positive : ∀ j ≥ 2, 0 < margin j

def Plan.uniform (P : Plan M A i h d ε C δ) (U : Refinement) :=
  let T := P.dial.T
  let m := (ev P.dial.state (tick P.dial)).re
  Real.log (dimension R T) ≤ U.bound * Real.log R ∧
  ‖tick P.dial P.dial.state - m • P.dial.state‖ ≤ U.bound / width R ∧
  T ≤ R^U.bound ∧ P.base.frame.D ≤ R^U.bound ∧
  P.shellScale ∈ Set.Ioc 0 U.bound ∧ (P.tape.n : ℝ) ≤ U.bound * R^U.bound ∧
    P.route.delay = AppliedControls.delayKernel U.delayDensity R

def Run.peaks {P : Plan M A i h d ε C δ} {z : P.Settings}
    (V : Run P z) (U : Refinement) (k : ℕ) : Prop :=
  ∀ j ∈ Finset.Icc 2 k, Page.maximum B.pair F i V.read R (1/(j:ℝ)) (U.margin j)

def oneRequest (ε : ℝ) (U : Refinement) :=
  (∀ i, (Q i).uniform U) ∧
  0 < Fintype.card (Settings Q) ∧
  (∑ i, (wordCost (Q i).timing:ℝ)) ≤ R^(4+ε) ∧
  (∀ i, ∀ z : (Q i).Settings, Nonempty (Run (Q i) z))

def operated (ε ξ γ : ℝ) (U : Refinement) (k : ℕ) :=
  oneRequest Q ε U ∧
    ∃ realization : ∀ i, ∀ z : (Q i).Settings, Run (Q i) z,
      1-ε ≤ probabilityOf (fun z : Settings Q => ∀ i,
        let V := realization i (z i)
        V.peaks U k ∧ V.success ε ξ γ)

def retains (I : Inputs B) (Q : JointPlans M A h d ε C δ) :=
  ∀ i, OldPrompt.Captured I i R (lt_of_lt_of_le (zero_lt_one.trans A.floor) h) (Q i).oldList δ

def release (M : Body.Assignment f p) (A : Occupation B) :=
  ∃ I : Inputs B, I.onOccupation A b ∧
  ∃ s : ℕ → Mesh, refines s ∧ ∃ U : Refinement, ∀ k : ℕ,
    ∀ ε ∈ Set.Ioo (0:ℝ) 1, ∀ γ > (0:ℝ), ∃ ξ > (0:ℝ),
      ∀ᶠ n in atTop, ∃ C > (1:ℝ),
        ∀ᶠ R in atTop, ∃ h : R ≥ A.first,
          ∃ Q : JointPlans M A h (s n) ε C (R^(-(n:ℝ))),
            retains I Q ∧ operated Q ε ξ γ U k

theorem oneDraw (r : ∀ i, ∀ z : (Q i).Settings, Run (Q i) z)
    {z : Settings Q} {ξ γ : ℝ}
    (good : ∀ i, (r i (z i)).success ε ξ γ) :
    (r false (z false)).success ε ξ γ ∧ (r true (z true)).success ε ξ γ :=
  ⟨good false,good true⟩

end Driven
end BH

end Release

end QG.Canonical
