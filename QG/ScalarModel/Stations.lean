import QG.ScalarModel.Shares
import QG.ScalarModel.FaceInverse

/-! Volume III · Strict seed boxes, transported axes, low-energy synthesis and a common
write. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal ComplexOrder ComplexConjugate
namespace QG.ScalarModel

open scoped Classical
open Null Shares
namespace Stations
variable {c : Constants} {x : Realized c} {e : Background x} {b : ℝ} {H : Harmonics}
variable {χ : Test} {N : ℕ}

def faceSlopes (g : Metric4) (b : ℝ) : Param :=
  let h := g (0,b • axis 2)
  let n := lapseOf h
  let u := h 1 1
  (n*u^(-3/2:ℝ), n*Real.sqrt u)

structure Prior (e : Background x) (χ : Test) (b : ℝ) (H : Harmonics) where
  center : Param
  radius : ℝ
  positive : 0 < radius ∧ radius < center.1 ∧ radius < center.2
  C : ℝ
  lower : 1 ≤ C
  z : Param → Label
  seed : ∀ θ ∈ Metric.closedBall center radius, Seed c χ θ (z θ)
  D : ∀ θ, Diamond e b (z θ)
  right : ∀ θ ∈ Metric.closedBall center radius, Inverse H (D θ) true C
  fullRank : ∀ θ ∈ Metric.closedBall center radius,
    let f := fun y => faceSlopes (D y).g b
    DifferentiableAt ℝ f θ ∧ (fderiv ℝ f θ).ker = ⊥
  layer : Band
  interior : ∀ θ ∈ Metric.closedBall center radius,
    closure layer.range ⊆ Set.Ioo 0 (D θ).B
  disks : Fin 5 → Disk
  apart : Pairwise fun i j => Disjoint (disks i).region (disks j).region
  time : ℝ
  future : 0 < time ∧ ∀ θ ∈ Metric.closedBall center radius, Set.Icc 0 time ⊆ (D θ).slab

def Prior.box (P : Prior e χ b H) := Metric.closedBall P.center P.radius

variable (w : Field x) (S : History → Tangent) (P : Prior e χ b H)
variable {k : Scale N} {C₅ : Encoder}

def patchAt (θ : P.box) (L t : ℝ) (mask : Mask) :=
  generated (⋃ i ∈ mask, atMark w (P.right θ.val θ.property) S L t
    (patch H (P.D θ.val) P.layer.range (P.disks i)))

def blank (θ : P.box) (L : ℝ) (ρ : State x.H) :=
  ∀ A, ρ.read A = ev (entrance w (P.z θ.val) L x.o) A

def held (θ : P.box) (L t : ℝ) (Y : Profile) :=
  dilate L ((S [(P.z θ.val,t)]).direct ((P.right θ.val θ.property).f Y))

def synthesize (f : k.Ports → Bool → Amp) (a : k.Ports → Bool → ℝ) :=
  ∑ i, ∑ j, a i j • f i j

def boundedAxes (k : Scale N) (b C : ℝ) (f : k.Ports → Bool → Amp) :=
  Shift (fun i => f i false) (fun i => f i true) ∧
    ∀ a : k.Ports → Bool → ℝ,
      let r := ∑ i, ∑ j, (a i j)^2
      let u := synthesize (k := k) f a
      let y := weightedAmp u (fun v => Real.sqrt (b*‖v‖))
      Amplitude y ∧ (N:ℝ)*r/C ≤ normAmp y^2 ∧ normAmp y^2 ≤ C*N*r ∧
      ∀ j : ℕ, j ≤ 8 →
        let g := weightedAmp u fun v => (1+b*‖v‖)^j
        Amplitude g ∧ normAmp g ≤ C*(N:ℝ)^j*Real.sqrt r

structure Slots (P : Prior e χ b H) (k : Scale N) where
  sample : P.box → k.Ports → Bool → Profile
  shape : ∀ θ i s, sample θ i s ∈
    patch H (P.D θ.val) P.layer.range (P.disks i.2.2) ∧
    (∀ j, j.type ≠ .odd → sample θ i s j = 0)
  date : Fin k.rows → ℝ
  reserved : ∀ i, date i ∈ Set.Ioo 0 P.time
  ordered : StrictMono date

def uses (A : Slots P k) (θ : P.box) (L t : ℝ)
    (T : OscFrame w k.Ports) :=
  ∀ i, T.q i = held S P θ L t (A.sample θ i false) ∧
    T.p i = held S P θ L t (A.sample θ i true)

def groupAt (k : Scale N) (j : Fin k.s) (r : Option (Fin 5 × Fin k.rows)) :=
  Finset.univ.filter fun i : k.Ports => i.2.1 = j ∧
    match r with
    | none => True
    | some (u,v) => i.2.2 = u ∧ i.1.1 = v

def envelope (c : Constants) (L t σ : ℝ) (h : ℝ → ℝ) {K : Hilbert}
    (V : Op K) (u : ℝ) :=
  if |u/L-t| ≤ σ then (c.hbar/L*h (u/L-t)) • V else 0

def chargeGaps (P : Apparatus x) (R : Columns P.equipment (RegisterIndex k))
    (b L C : ℝ) :=
  ∃ d : Fin k.s → ℝ, (∀ j, let a := (N:ℝ)*k.m/(b*k.s)
                         a/C ≤ d j ∧ d j ≤ C*a) ∧
    ∀ n y v, v ∈ P.A.operator.domain → ∀ j : Fin k.s,
      let h := (j,none)
      y h = false → (v:P.equipment.E) = R.V (n,y) ((R.V (n,y)).toContinuousLinearMap.adjoint v) →
      let u := R.V (n,Function.update y h true) ((R.V (n,y)).toContinuousLinearMap.adjoint v)
      rawMean P.A u - rawMean P.A v = c.hbar/L * d j * ‖v‖^2

structure Writer (w : Field x) (S : History → Tangent) (P : Prior e χ b H)
    (A : Slots P k) (E : Code k C₅) (θ : P.box) (L C : ℝ) where
  σ : ℝ
  h : ℝ → ℝ
  length : let a := k.s*b/((N:ℝ)*k.m)
           a/C ≤ 2*σ ∧ 2*σ ≤ C*a ∧ pulse h σ ∧ 3*σ < P.time
  lab : Apparatus x
  T : OscFrame w k.Ports
  central : uses w S P A θ L (2*σ) T
  R : Columns lab.equipment (RegisterIndex k)
  ports : Pull k.Message lab.equipment
  fresh : EncodedStock E R ports
  gaps : chargeGaps lab R b L C
  V : Fin k.s → Op lab.H
  cuts : ∀ j, exchangeCut lab T R (groupAt k j none) (j,none)
    ⌊C*k.m/k.s⌋₊ (V j)
  F : ℝ → Op lab.H
  program : F = envelope c L (2*σ) σ h (∑ j, (1+V j))
  field : State x.H
  prepared : blank w P θ L field
  start : Pull k.Message lab.H
  initial : initializeStock lab start field ports
  U : ℝ → Unitary lab.H lab.H
  actual : Evolved lab F 0 (3*L*σ) U

variable {w S P} {A : Slots P k} {E : Code k C₅} {θ : P.box} {L C : ℝ}
def Writer.written (W : Writer w S P A E θ L C) :=
  W.start ∘ pullOp (W.U (3*L*W.σ))
def Writer.fieldMap (W : Writer w S P A E θ L C) :=
  W.written ∘ W.lab.split.left.pull

def Writer.readAt (W : Writer w S P A E θ L C) (t : ℝ) :=
  W.written ∘ pullOp (W.lab.free (L*(t-3*W.σ)))

def Writer.price (W : Writer w S P A E θ L C) : Prop :=
  let base := stateMean W.field x.D.energy
  let work := C*c.hbar*(N:ℝ)^4/(L*b)
  L/C ≤ base ∧ base ≤ C*L ∧
    (∀ ρ, ∃ σ, Reduced W.ports ρ σ ∧ MeanBound σ W.lab.A work) ∧
    AtMostWork W.lab W.F W.start 0 (3*L*W.σ) base work

end Stations
end QG.ScalarModel
