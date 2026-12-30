import QG.ScalarModel.BlackHoles.Incident
import QG.Canonical.BlackHoles.Exterior
import QG.Canonical.BlackHoles.Complement
import QG.Canonical.BlackHoles.ReleasedColumn
import QG.Canonical.BlackHoles.NumberRails
import QG.Canonical.BlackHoles.TrainTransfer
import QG.Canonical.BlackHoles.AxialInput

/-! Volume IV · The trapped interval, capture of the partner and the joint field and memory
operations. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal ComplexOrder ComplexConjugate
open scoped Classical Matrix.Norms.Frobenius
namespace QG.Canonical
open QG.ScalarModel

section Axial
open QG.ScalarModel.Null
namespace BH
open QG.ScalarModel.BH
variable {c : Constants} {x : Realized c} {w : Field x}
variable {J : ℝ} {a : Pair J} {F : Barrier} {f : Factors x}
variable {B : BH.System w f J F} {i : Bool} {R κ : ℝ}

def trappedTime (B : BH.System w f J F) (i : Bool) (R : ℝ) :=
  let y := (B.pair.ref i).evolution.launch
  R*(y (3/2)-y 8)
def graph (B : BH.System w f J F) (i late : Bool) :=
  let y := (B.pair.ref i).evolution
  y.D (y.launch (if late then 3/2 else 8))

structure Strip (B : BH.System w f J F) where
  a : ℝ
  b : ℝ
  β : ℝ → ℝ
  profile : B.pair.width < a ∧ a < b ∧ (∀ n : ℕ, ContDiff ℝ n β) ∧
    tsupport β ⊆ Set.Ioo a b ∧ (∫ v, β v^2) = 1
  collar : ∃ d > (0:ℝ), ∀ i t, ∀ v ∈ Set.Icc a b,
    let y := graph B i t
    ∃ ρ > (0:ℝ), (y.vr ρ).1 = v ∧ (if t then
      (y.vr ρ).2 + d ≤ 2*(B.pair.ref i).g.m (y.vr ρ) else 8+d ≤ (y.vr ρ).2)

def master (L : Strip B) (i t : Bool) (κ : ℝ) (p : Bool) (ρ : ℝ) :=
  let u := ((graph B i t).vr ρ).1
  L.β u / Real.sqrt κ * if p then Real.sin (κ*u) else Real.cos (κ*u)

def oddRaw (L : Strip B) (i t : Bool) (κ : ℝ) (m : Fin 5) (p : Bool) : Amp :=
  let d := graph B i t
  let C := polarA units 6
  let γ := units.gamma
  let u := master L i t κ p
  let v := fun ρ => (d.vr ρ).1
  let a := fun ρ => (d.vr ρ).2
  let h := fun (f : ℝ → ℝ) (x : Space3) => angularTensor B.H (angularIndex m) x
    (0,f ‖x‖/‖x‖^2,0,deriv f ‖x‖/2)
  let F := fun ρ => -4*a ρ*deriv u ρ/(C*κ^2*deriv v ρ^2)
  let G := fun ρ => 4*a ρ*u ρ/(2*C*γ*(a ρ/ρ)^2)
  fun k => Sum.elim (fun j =>
    (‖k‖*ttTransform (h F) k j.1 j.2/Real.sqrt (2*γ) +
      Complex.I*Real.sqrt (2*γ)*ttTransform (h G) k j.1 j.2)/Real.sqrt (2*‖k‖)) (fun _ => 0)

def oddAxes (L : Strip B) (i t : Bool) (κ : ℝ) : Frame5 :=
  fun j p =>
    let a := oddRaw L i t κ j
    (Real.sqrt (skew (a false) (a true)))⁻¹ • a p

def chosenBandwidth (B : BH.System w f J F) (R : ℝ) :=
  sInf (B.clock.s.band '' AxialInput.regularIndices B.pair R)
def carrier (B : BH.System w f J F) (R : ℝ) := Real.sqrt (chosenBandwidth B R)

structure Columns (L : Strip B) (i : Bool) (R κ : ℝ) where
  positive : 0 < R ∧ 0 < κ
  rails : Fin 2 ↪ Fin 5
  standard : Frame5
  orthogonal : canonical standard ∧ ∀ j p, standard j true = Complex.I • standard j false ∧
    ∀ m q, pairAmp (standard j p) (oddAxes L i false κ m q) = 0
  standardAxial : AxialInput.Standard B.H standard
  physical : OscFrame w (Fin 5)
  number : NumberRails.Physical physical rails
  terminal : ∀ j, physical.q j = dilate (length c R) (oddAxes L i true κ j false) ∧
    physical.p j = dilate (length c R) (oddAxes L i true κ j true)
  initial : canonical (oddAxes L i false κ)
  change : Unitary x.H x.H
  exchange : ∀ u, Amplitude u → ∀ v, change (x.F.D u v) =
    x.F.D (symplecticSwap standard (oddAxes L i false κ) u) (change v)
  one : Fin 2 → x.H.E
  wave : ∀ j, (∀ n, n ≠ 1 → x.F.wave n (one j) =ᵐ[volume] 0) ∧
    ∀ᵐ k ∂volume, ∀ a, x.F.wave 1 (one j) k a =
      Real.sqrt 2 * standard (rails j) false (k 0) (a 0)
  enter : Iso Letters x.H
  bare : enter (ket 0) = input B i R
  axial : ∀ j, enter (ket j.succ) = load (B.pair.ref i) w R 8
    (x.J (x.F.scaling (length c R) (change (one j))))
  parity : AxialInput.Parity x B.H
  launchParity : parity.launch change enter
  lift : Iso Qubit Letters
  pair : ∀ j, lift (ket j) = ket j.succ

variable {L : Strip B} (A : Columns L i R κ)
def Columns.atTime (t : ℝ) := (elapsed x t).toLinearIsometry.comp A.enter
theorem Columns.atTime_bare (t : ℝ) : A.atTime t (ket 0) = actual B.pair w i R t := by
  change elapsed x t (A.enter (ket 0)) = _
  rw [A.bare]
  rfl

def Columns.bit (t : ℝ) := (A.atTime t).comp A.lift
def Columns.trapped := A.bit (trappedTime B i R)
def Columns.algebra := A.physical.axes (Set.range A.rails)

def Capture (δ dE : ℝ) :=
  (∀ v, ‖v‖ = 1 → |measuredEnergy x (A.bit 0 v) - measuredEnergy x (input B i R)| ≤ dE) ∧
  A.number.close A.trapped δ ∧
  RestrictedPrivacy (isometry A.trapped) (commutant A.algebra) (2*δ)

structure Occupation (B : BH.System w f J F) where
  strip : Strip B
  first : ℝ
  floor : 1 < first
  cols : ∀ i, ∀ R ≥ first, Columns strip i R (carrier B R)
  fixedRange : ℝ → ℝ → Prop
  fixed : ∀ᶠ k in atTop, ∀ᶠ R in atTop, fixedRange k R
  fixedColumns : ∀ i k R, fixedRange k R → Columns strip i R k
  nativeBands : AxialInput.NativeBands B.Y.path first
  fittedTangent : Bool → ℝ → ℝ → Tangent
  linearized : ∀ i R, first ≤ R → AxialInput.Along B.Y.path i R (fittedTangent i R)
  growingTransport : ∃ C > (0:ℝ), ∀ i R, first ≤ R →
    let k := carrier B R
    AxialInput.transport (fittedTangent i R (AxialInput.slabEnd B.pair i))
      (oddAxes strip i false k) (oddAxes strip i true k)
      (C * (k^(-1/2:ℝ) + (chosenBandwidth B R)^(-4:ℝ)))
  fixedTransport : ∃ C > (0:ℝ), ∀ᶠ k in atTop, ∀ η > (0:ℝ), ∀ᶠ R in atTop,
    first ≤ R ∧ ∀ i, fixedRange k R →
      AxialInput.transport (fittedTangent i R (AxialInput.slabEnd B.pair i))
        (oddAxes strip i false k) (oddAxes strip i true k) (C*k^(-1/2:ℝ)+η)
  bandwidth : big atTop (fun R => 1+Real.log R) (chosenBandwidth B) ∧
    subpower atTop id (chosenBandwidth B) 0

def CaptureTests (A : Occupation B) :=
  ∃ C > (0:ℝ), ∀ ε > (0:ℝ),
    (∀ᶠ R in atTop, ∀ h i, Capture (A.cols i R h)
      (C*(carrier B R)^(-1/2:ℝ)+R^(-1+ε)) (R^(-1+ε))) ∧
    ∀ᶠ k in atTop, ∀ η > (0:ℝ), ∀ᶠ R in atTop, ∀ i,
      ∃ h : A.fixedRange k R,
        Capture (A.fixedColumns i k R h) (C*k^(-1/4:ℝ)+η) (R^(-1+ε))

end BH

end Axial

section Storage
open QG.ScalarModel.Null
namespace BH
open QG.ScalarModel.BH
variable {c : Constants} {x : Realized c} {w : Field x}
variable {J : ℝ} {a : Pair J} {F : Barrier} {f : Factors x}
variable {B : BH.System w f J F} {i : Bool} {R κ : ℝ}

variable {H A : Hilbert}

def preopen (B : BH.System w f J F) (i : Bool) (R gap : ℝ) :=
  Set.Icc (startTime B R) ((sourceEnd B.pair i-gap)*R^3)

def within (B : BH.System w f J F) (b : Radius) (i : Bool) (R t : ℝ) :=
  dagger b.b * means B i R t

/-- Signed complementary release on the complete successful marginal.
The flat failure branch has zero normal reading. -/
def columnHold (B : BH.System w f J F) (t : ℝ) (l : Tag) : ℝ :=
  if hl : valid B.clock.s l then hold (B.wave.value l hl) t else 0

def holdBound (B : BH.System w f J F) (R t ε : ℝ) (μ : Measure Tag) : Prop :=
  Integrable (columnHold B t) μ ∧ |∫ l, columnHold B t l ∂μ| ≤ R*ε

def charges (B : BH.System w f J F) (i : Bool) (R t ε : ℝ) (U atActivation : Iso A x.H) :=
  let m := muLaw B.pair F i (min (t/R^3) (sourceEnd B.pair i))
  (∀ v, ‖v‖ = 1 →
    let ψ := ordinary x (U v)
    rms B.prices.hard ψ (R*m) (R*ε) ∧ rms (B.prices.travelling R) ψ (R*(1-m)) (R*ε) ∧
    holdBound B R t ε ((B.Y.μ (startTime B R) (atActivation v)).restrict {l | selected l})) ∧
    |S_hold B.wave (labels B i R) t| ≤ R*ε

def Storage (A : Occupation B) (b : Radius) :=
  ∀ i, ∀ gap ∈ Set.Ioo (0:ℝ) (sourceEnd B.pair i), ∀ ε > (0:ℝ), ∀ᶠ R in atTop,
    ∀ h, ∃ P : Sides x R, ∀ t ∈ preopen B i R gap,
      let E := A.cols i R h
      charges B i R t ε (E.atTime t) (E.atTime (startTime B R)) ∧
        stores P (within B b i R t) (E.atTime t) (E.bit t) ε

theorem beforeOpening {t gap : ℝ} (B : BH.System w f J F) (h : t ∈ preopen B i R gap)
    (d : 0 < gap) (r : 0 < R) : t < sourceEnd B.pair i*R^3 :=
  h.2.trans_lt (mul_lt_mul_of_pos_right (sub_lt_self _ d) (by positivity))

end BH

end Storage

section Train
open QG.ScalarModel.Null
namespace BH
open QG.ScalarModel.BH
variable {c : Constants} {x : Realized c} {w : Field x}
variable {J : ℝ} {a : Pair J} {F : Barrier} {f : Factors x}
variable {B : BH.System w f J F} {i : Bool} {R κ : ℝ}

open RecordTape

variable {T : ℝ}
structure Train (B : BH.System w f J F) (i : Bool) (r : Radius) (T R C : ℝ) where
  tape : Tape
  cuts : Marginals tape
  n : ℕ
  bands : Fin n → BandPackets
  apart : Pairwise fun a b => Disjoint (tsupport (bands a).g) (tsupport (bands b).g)
  address : Fin tape.n ↪ ModeIndex × Fin n × ℕ
  cells : TrainTransfer.Cells T
  harmonics : Finset ModeIndex
  complete : ∀ j ν k, (j, ν, k) ∈ Set.range address ↔
    j ∈ harmonics ∧ cells.covers (TrainTransfer.site T R (bands ν) k)
  dated : ∀ j, tape.time j ∈ Set.Icc 0 T ∧
    tape.time j = TrainTransfer.site T R (bands (address j).2.1) (address j).2.2
  external : Channel x.H tape.H
  outerAccess : Accessible (supportedLabels x {p | 3*R*c.length < ‖p‖ ∧
    ‖p‖ < C*R^3*c.length}) external.pull
  interior : ℕ
  body : Channel x.H (Dits interior)
  internal : Accessible (inside x (within B r i R (T*R^3))) body.pull
  joint : Hilbert
  bank : Split tape.H (Dits interior) joint
  channel : Channel x.H joint
  jointRead : ∀ P Q, channel.pull (bank.left.pull P * bank.right.pull Q) =
    external.pull P * body.pull Q

variable {b : Radius} {C : ℝ} (D : Train B i b T R C)
def Train.shell (_D : Train B i b T R C) : Algebra x.H :=
  supportedLabels x {p | 3*R*c.length < ‖p‖ ∧ ‖p‖ < C*R^3*c.length}

def Train.wave (j : Fin D.tape.n) :=
  let a := D.address j
  dilate (length c R) (mode B.H a.1 (bandWave (D.bands a.2.1) a.2.2))

def Train.transfers (U : Iso Letters x.H) (ε resetError : ℝ) :=
  ∃ (A : OscFrame w (Fin D.tape.n)) (Φ : Channel x.H D.tape.H)
    (W : TrainTransfer.WholeTrain (tape := D.tape) D.wave D.body D.bank D.channel Φ
      D.shell U resetError),
    (∀ i, normAmp (A.q i - TrainTransfer.packetQ (D.wave i)) +
      normAmp (A.p i - TrainTransfer.packetP (D.wave i)) ≤ ε) ∧
    (∀ y z : D.tape.String, (∀ i, (y i).val+1 < D.tape.digits i ∧
        (z i).val+1 < D.tape.digits i) →
      Φ.pull (mu y z) = W.frameOp ((A.V (fun i => (y i).val)).toContinuousLinearMap.comp
        (A.V (fun i => (z i).val)).toContinuousLinearMap.adjoint)) ∧
    (∃ Q : Op D.tape.H, Q = (∑ y : D.tape.String, if ∃ i, (y i).val+1 = D.tape.digits i then diag y else 0) ∧
      ∀ v, ‖v‖ = 1 → (ev (U v) (Φ.pull Q)).re ≤ ε) ∧
    ErrorLE (isometry U ∘ D.external.pull) (isometry U ∘ Φ.pull) ε ∧
    A.axes Set.univ ⊆ D.shell ∧ Accessible D.shell Φ.pull

def Train.occupied (U : Iso Letters x.H) (n : ℕ) (ε resetError : ℝ) :=
  D.transfers U ε resetError ∧
  (∀ ρ : State Letters, ∃ τ, Reduced (isometry U ∘ D.channel.pull) ρ τ ∧
    prefixSizes D.cuts D.bank τ (oldEntropy B.pair F i) T R ε n ∧
    (Pure ρ → distill D.bank τ (oldEntropy B.pair F i T * R^2) ε (ε*R^2))) ∧
  ∃ τ, VacuumRestriction x D.channel.pull τ ∧ prefixSizes D.cuts D.bank τ 0 T R ε n

def subspaces (B : BH.System w f J F) (i : Bool) (T ε δ : ℝ) (U : Iso Letters x.H)
    (R : ℝ) :=
  ∃ D : Sides x R, typical D U (oldEntropy B.pair F i T) ε δ

def ReceiverTests (A : Occupation B) (b : Radius) :=
  ∀ i, ∀ T ∈ Set.Ioo 0 (sourceEnd B.pair i), ∃ C > 2*T+2,
    ∀ requested : Finset ℝ, (∀ y ∈ requested, y ∈ Set.Icc 0 T) →
    ∃ (D : ∀ R ≥ A.first, Train B i b T R C),
      (∀ R h, (D R h).cells.hasCuts requested) ∧
      (∀ η > (0:ℝ), ∀ᶠ R in atTop, ∀ h, (D R h).cells.margin ≤ η ∧ (D R h).cells.mesh ≤ η) ∧
      (∀ j, ∀ᶠ R in atTop, ∀ h, j ∈ Set.range (fun k => ((D R h).address k).1)) ∧
      (∀ j : ModeIndex, ∀ b > (1:ℝ), ∀ η > (0:ℝ), ∀ᶠ R in atTop, ∀ h,
        TrainTransfer.uncovered (tape := (D R h).tape) (D R h).bands (D R h).address j b ≤ η) ∧
      (∀ j : ModeIndex, ∀ b > (1:ℝ), ∀ η > (0:ℝ), ∀ᶠ R in atTop, ∀ h,
        ∀ y ∈ Set.Icc 0 T,
          TrainTransfer.uncoveredAt (tape := (D R h).tape) (D R h).bands
            (D R h).address j b y η ≤ η) ∧
      (∀ ε > (0:ℝ), ∀ᶠ R in atTop, ∀ h, ∀ y ∈ Set.Icc 0 T,
        ∃ j, |(D R h).tape.time j-y| ≤ ε) ∧
      ∀ n, ∀ ε > (0:ℝ), ∀ q > (0:ℝ), ∀ᶠ R in atTop, ∀ h,
        let V := (A.cols i R h).atTime (T*R^3)
        (D R h).occupied V n ε (R^(-q)) ∧ subspaces B i T ε (R^(-q)) V R

end BH

end Train

section FreshWrite
open QG.ScalarModel.Null
namespace BH
open QG.ScalarModel.BH
variable {c : Constants} {x : Realized c} {w : Field x}
variable {J : ℝ} {a : Pair J} {F : Barrier} {f : Factors x}
variable {B : BH.System w f J F} {i : Bool} {R κ : ℝ}

variable {L : Strip B} (A : Columns L i R κ)
structure FreshWrite (A : Columns L i R κ) where
  input : Hilbert
  source : Split Letters Qubit input
  output : Hilbert
  spent : Split x.H Qubit output
  swap : Unitary output output
  action : ∀ (n : Fin 5 → ℕ) j, ∃ (m : Fin 5 → ℕ) (a : Fin 2),
    (∀ l, l ∉ Set.range A.rails → m l = n l) ∧
    let k := orderDoublet (n ∘ A.rails)
    orderDoublet (m ∘ A.rails) = 2*(k/2) + (j : Fin 2).val ∧ (a : Fin 2).val = k%2 ∧
    ∀ v, swap (spent.pair (A.physical.V n v) (ket j)) = spent.pair (A.physical.V m v) (ket a)
  zero : Iso input output
  preparation : ∀ v u, zero (source.pair v u) =
    spent.pair (A.atTime (trappedTime B i R) v) u
  localSwap : unitaryOp swap ∈ generated ((spent.left.pull '' A.algebra) ∪ Set.range spent.right.pull)

variable {A} (W : FreshWrite A)
def FreshWrite.before := isometry W.zero ∘ W.spent.left.pull
def FreshWrite.after := isometry W.zero ∘ pullOp W.swap ∘ W.spent.left.pull
def FreshWrite.reached (t : ℝ) :=
  W.after ∘ pullOp (elapsed x (t-trappedTime B i R))

def fixedPrior (ρ : State Letters) (Φ : Pull Qubit W.input) :=
  IsChannel Φ ∧ ∀ X Z, Φ (W.source.left.pull X * W.source.right.pull Z) = ρ.read X • Z

structure InternalRead (W : FreshWrite A) (b : Radius) (t : ℝ) where
  apparatus : Apparatus x
  blank : State apparatus.equipment
  fresh : Pull x.H apparatus.H
  initiate : Fresh apparatus.split blank fresh
  control : Op apparatus.H
  locality : control ∈ apparatus.lab (inside x (within B b i R t))
  positive : IsSelfAdjoint control ∧ ‖control‖ ≤ Real.pi ∧ ∀ v, 0 ≤ (ev v control).re
  shape : ℝ → ℝ
  bump : smoothDensity shape 0 1
  U : ℝ → Unitary apparatus.H apparatus.H
  actual : Evolved apparatus (fun s => (c.mass*shape (s/c.length)) • control) 0 c.length U
  decoder : Channel apparatus.equipment Qubit

variable {b : Radius} {t : ℝ} {W} (D : InternalRead W b t)
def InternalRead.on (u : ℝ) := W.reached (t-1) ∘ D.fresh ∘ pullOp (D.U (u*c.length))
def InternalRead.result := D.on 1 ∘ D.apparatus.split.right.pull ∘ D.decoder.pull
def InternalRead.work (ρ : State W.input) :=
  ∫ u in (0:ℝ)..1, |deriv D.shape u * (ρ.read (D.on u D.control)).re|

def newBitTests (δ δ' p C : ℝ) :=
  ErrorLE D.result W.source.right.pull δ ∧
  energyChange x (W.reached t) (D.on 1 ∘ D.apparatus.split.left.pull) p ∧
  (∀ ρ, D.work ρ ≤ C) ∧
  ∀ ρ, ∃ Φ, fixedPrior W ρ Φ ∧
    (∃ V : Unitary Qubit Qubit, ErrorLE (Φ ∘ D.result ∘ pullOp V) (identityOp Qubit) δ') ∧
    privateScore (Φ ∘ W.reached t) (outside x (within B b i R t)) δ

def FreshTests (A : Occupation B) (b : Radius) :=
  ∃ C > (0:ℝ), ∀ᶠ k in atTop, ∀ i, ∀ gap ∈ Set.Ioo (0:ℝ) (sourceEnd B.pair i),
    ∀ ε > (0:ℝ), ∀ q > (0:ℝ), ∀ᶠ R in atTop,
      ∃ h : A.fixedRange k R, ∃ W : FreshWrite (A.fixedColumns i k R h),
        energyChange x W.before W.after (R^(-1+ε)) ∧
        ∀ t ∈ preopen B i R gap, ∃ D : InternalRead W b t,
          newBitTests D (R^(-1+ε)) (R^(-2+ε)) (R^(-q)) C

end BH

open QG.ScalarModel.BH in
def Purification {c : Constants} {x : Realized c} {w : Field x}
    {f : Factors x} {J : ℝ} {F : Barrier} {B : BH.System w f J F}
    (A : BH.Occupation B) (b : Radius) :=
  entropyCalibration F ∧ BH.CaptureTests A ∧ BH.Storage A b ∧ BH.ReceiverTests A b

end FreshWrite

section FrontLaw
open QG.ScalarModel.Null
namespace BH
open QG.ScalarModel.BH
variable {c : Constants} {x : Realized c} {J : ℝ} {s : Schedule}

variable {w : Field x} {f : Factors x} {F : Barrier} {B : BH.System w f J F}
namespace Front
open QG.ScalarModel.BH.Front

structure Read (B : BH.System w f J F) (e : ℝ) (μ : Measure Mat3) (C : Centre) where
  H : Hilbert
  L : Spectral H Fine
  enter : Between x.H H
  marginal : ∀ t v, ((L.law (enter v)).map (redated t)).map Prod.fst =
    (B.Y.μ t v).restrict {l | selected l}
  covariant : ∀ v, (L.law (enter v)).map reverse =
    L.law (enter (x.θ.boundary.symmetry.sign v))
  U : Splitter x
  probes : Probes
  vac : Op x.H
  selection : IsSelfAdjoint vac ∧ vac*vac = vac ∧ ∀ v, vac v = v ↔ annulusEmpty x e v
  zeros : ∀ v, ∀ᵐ q ∂L.law (enter v), ∀ i ≥ probes.n q.1.1, q.2.2 i = 0
  measure : ∀ v, ∀ j ≥ B.clock.s.floor,
    ∃ y, LineFibre B.clock j (blockVector B.clock j v) y ∧
      ∀ b z, (∃ k : ℤ, b = k*weight B.clock.s j ∧ 0 < b) →
        (∃ n : ℕ, z = n*B.clock.s.ζ j ∧ z ≤ 1/8) →
        ∀ E S, MeasurableSet E → MeasurableSet S → ∀ t,
          (∫ q in slice j b z E S, character probes j t q.2.2 ∂L.law (enter v)) =
            ∫ u in {u | -u ∈ E ∧ 3*Δ B.clock.s j < clockSpeed B.clock.s j*u},
              cloud probes j U μ C t S (vac (analysed B.clock B.Y.Z j b z y u))

variable {e : ℝ} {μ : Measure Mat3} {C : Centre}
def distribution (r : Read B e μ C) (i : Bool) (R : ℝ) :=
  let t := startTime B R
  (r.L.law (r.enter (actual B.pair w i R t))).map (redated t)

end Front

end BH

end FrontLaw

section SignedFront
open QG.ScalarModel.Null
namespace BH
open QG.ScalarModel.BH
variable {c : Constants} {x : Realized c} {J : ℝ} {s : Schedule}

variable {w : Field x} {f : Factors x} {F : Barrier} {B : BH.System w f J F}
namespace Front
open QG.ScalarModel.BH.Front

def frontError (b : Pair J) (i : Bool) (R : ℝ) (l : Tag) (g : Wave) :=
  let a := b.ref i
  let d := fun t => front l g R t - deriv a.escape.out (t+a.evolution.launch 8)
  (∫⁻ t, ENNReal.ofReal (d t^2)) +
    ∫⁻ t, ∫⁻ u, ENNReal.ofReal (((d t - d u)/(t-u))^2)

variable {e : ℝ} {μ : Measure Mat3} {C : Centre}
structure Profile (a : Read B e μ C) where
  pick : ℕ → ℝ → Readout → Wave
  signed : ∀ j u z, z ≠ 0 → pick j u (-z) = -pick j u z
  unit : ∀ j u z, promptShape (pick j u z)
  finite : ∀ j, Set.Finite {g | ∃ u z, g = pick j u z}
  measurable : ∀ j k, Measurable (fun z : ℝ × Readout => pick j z.1 z.2 k)
  typical : ∀ i, rapid atTop id fun R => (distribution a i R).real {q | ¬q.2.1 ∨ q.2.2 = 0}
  approximates : ∀ i, Tendsto (fun R =>
    ∫⁻ q, frontError B.pair i R q.1
      (pick q.1.1 (M q.1/r q.1.1) ((Real.sqrt 2/r q.1.1) • q.2.2)) ∂distribution a i R)
    atTop (𝓝 0)

variable {a : Read B e μ C} (P : Profile a)
def pulse (l : Tag) (z : Readout) :=
  P.pick l.1 (M l/r l.1) ((Real.sqrt 2/r l.1) • z)

def displacement (l : Tag) (z : Readout) :=
  dilate (length c (M l)) (promptWave l (pulse P l z) B.H)

/-- At startup the optical delay is off. Specify the coherent
component relative to the centred outgoing scalar before free flight. -/
def atStart {R : ℝ} {l : Tag} (b : Recoil x R l) (z : Readout) :=
  ∃ v, b.Φ 0 = x.F.D (displacement P l z) v ∧
    ∀ g, Annular g → ScalarOnly g → v ∈ (w.freeΦ g).operator.domain ∧ rawMean (w.freeΦ g) v = 0

theorem opposite (l : Tag) (z : Readout) (h : (Real.sqrt 2/r l.1) • z ≠ 0) :
    pulse P l (-z) = -pulse P l z := by
  unfold pulse
  rw [smul_neg, P.signed _ _ _ h]

end Front

end BH

end SignedFront

section Incident
open QG.ScalarModel.Null
namespace BH
open QG.ScalarModel.BH
variable {c : Constants} {x : Realized c} {J : ℝ} {s : Schedule}
variable {w : Field x} {f : Factors x} {F : Barrier}

structure Inputs (B : BH.System w f J F) where
  e : ℝ
  above : 1 < e ∧ ∀ k, e < frequency c k →
    ∀ p : Fin 3 → Space3, k ∈ Set.range p → x.θ.boundary.cut.cut.weight p = 0
  rotations : Measure Mat3
  isotropic : uniformFrames rotations
  centre : ∀ n, Spins n → (Fin n → Bool) → Shell n → Mat3 → Space3
  recenter : ∀ n a h p Q, spinFrame Q → centreSample a h p Q (centre n a h p Q)
  conversion : ∀ X, FourCurrents x e X
  physical : ∀ X, physicalPorts (conversion X)
  read : Front.Read B e rotations centre
  profile : Front.Profile read
  rows : ∀ R > 0, ∀ l, valid B.clock.s l → ScalarModel.BH.Front.Readout → Recoil x R l
  launch : ∀ R h l hl z, Front.atStart profile (rows R h l hl z) z
  released : ReleasedColumn.OnSystem B e conversion read.vac (Front.pulse profile) rows
    (Front.distribution read)
  sharpVacuum : ∀ i, rapid atTop id (fun R => 1-(labels B i R).real {l | selected l})


end BH

end Incident

end QG.Canonical
