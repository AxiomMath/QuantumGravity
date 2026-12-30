import QG.ScalarModel.BlackHoles.EnergyRead
import QG.Canonical.BlackHoles.Powered
import QG.Canonical.BlackHoles.Clock
import QG.Canonical.BlackHoles.LateRanges
import QG.Canonical.BlackHoles.Precut
import QG.Canonical.BlackHoles.PolygonView
import QG.Canonical.BlackHoles.OpeningFrames
import QG.Canonical.BlackHoles.PartnerBody
import QG.Canonical.BlackHoles.PartnerEntry
import QG.Canonical.BlackHoles.PartnerCode
import QG.Canonical.BlackHoles.PartnerComparison
import QG.Canonical.BlackHoles.PartnerHistory
import QG.Canonical.BlackHoles.ExitBands
import QG.Canonical.BlackHoles.EntryFrame
import QG.Canonical.BlackHoles.BindingRanges
import QG.Canonical.BlackHoles.EmissionShift
import QG.Canonical.BlackHoles.EmissionSpace
import QG.Canonical.BlackHoles.OpeningAngle
import QG.Canonical.BlackHoles.PostCut
import QG.Canonical.BlackHoles.TravelHeight
import QG.Canonical.BlackHoles.FrozenField

/-! Volume V · The stopped and active clock spaces, their entry maps and the coherent old
column at activation. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal ComplexOrder ComplexConjugate
open scoped Classical Matrix.Norms.Frobenius
namespace QG.Canonical
open QG.ScalarModel

section Stationary
open QG.ScalarModel.Null
namespace BH
open QG.ScalarModel.BH
variable {c : Constants} {x : Realized c} {w : Field x}
variable {J : ℝ} {a : Pair J} {F : Barrier} {f : Factors x}
variable {B : BH.System w f J F} {i : Bool} {R κ : ℝ}

open RecordTape Page
namespace IdleLaw
open QG.ScalarModel.BH.IdleLaw

def stopped (B : BH.System w f J F) (s : ScalarModel.BH.IdleLaw.Setting) :=
  let l := tag s
  if h : valid B.clock.s l then
    let A := B.wave.value l h
    total l*prompt l + (∫ v in (0:ℝ)..last l,
      accepted (B.designs.design (total l)) (ρ A.h v))/M l
  else 0

def activeKey (B : BH.System w f J F) (s : ScalarModel.BH.IdleLaw.Setting) :=
  valid B.clock.s (tag s) ∧ s.2.1 ∈ Set.Icc (0.45*r s.1) (2.1*r s.1) ∧
    s.2.2 ≤ 1/16 ∧ stopped B s ∈ Set.Ico 0 (s.2.1/4) ∧
    (∃ n : ℤ, s.2.1 = n*weight B.clock.s s.1) ∧
      ∃ m : ℕ, s.2.2 = m*B.clock.s.ζ s.1

variable {s : ScalarModel.BH.IdleLaw.Setting} (d : Mesh s)
def entry (B : BH.System w f J F) :=
  Driven.nearest ((s.2.1-stopped B s-d.partner-reserve s)/spacing s)

end IdleLaw

end BH

end Stationary

section Combine
open QG.ScalarModel.Null
namespace BH
open QG.ScalarModel.BH
variable {c : Constants} {x : Realized c} {w : Field x}
variable {J : ℝ} {a : Pair J} {F : Barrier} {f : Factors x}
variable {B : BH.System w f J F} {i : Bool} {R κ : ℝ}

open RecordTape Page
namespace IdleLaw
open QG.ScalarModel.BH.IdleLaw

variable {s : ScalarModel.BH.IdleLaw.Setting} {d : Mesh s}

structure Opening (B : BH.System w f J F) (s : ScalarModel.BH.IdleLaw.Setting) where
  d : Mesh s
  initial : ℕ
  starting : initial = entry d B
  gates : Gates F d
  walk : Walk x B.H gates
  trace : ∀ m, main d m ∨ lowRange d m →
    traceLaw gates m (Real.exp (-length₂ s/d.C))
  orient : ℕ
  frame : Frames s orient (dimension d initial)
  resolution : (∫ g, angle g^2*frame.χ g^2 ∂frame.μ) ≤ d.C/(Jp s:ℝ)^2
  partnerFrame : PartnerFrame.Data s frame.μ
  ports : PartnerPorts.Data x B.H F d partnerFrame
  axes : PartnerSplit.Data ports
  history : PartnerHistory.Data walk axes
  transport : PartnerWalk.Data walk ports
  crossing : PartnerCode.Valid transport initial
  join : Combine x B.H s
  joinAmplitude : ∀ b f g, Amplitude f → Amplitude g → Amplitude (join.L b f g)
  working : ∀ h, r s.1*h ∈ plateau (r s.1) 16 → join.χ h = 1
  packed : Packed s
  image : Shape41 → Order
  polygonChart : PolygonView.Chart s frame.μ image
  polygonShapes : PolygonView.Shapes polygonChart packed

  radial : ℝ → ℝ
  guard : ageing s (B.clock.s.h s.1) radial
  turn : ℝ → ℝ
  shape : step turn (Real.pi/2) (3*Real.pi/2)
  χ : ℝ → ℝ
  ramp : step χ 0 1
  noSlots : ℕ
  terminal : ∀ i, ∀ n ≥ noSlots,
    let u := walk.body initial i x.o
    ‖(1-projector walk.empty) (walk.U^[n] u)‖ ≤ r s.1^(-Real.log (Real.log (r s.1)))

def gamma (P : Opening B s) (u : ℝ) :=
  Real.pi/2 * P.χ (1+(u-opens s)/Real.sqrt (r s.1))
def stepAt (P : Opening B s) (R u y : ℝ) :=
  ⌊max (R^3*y-u-opens s) 0 / period P.d⌋₊
def date (P : Opening B s) (u : ℝ) (k : ℕ) :=
  u+opens s+k*period P.d
end IdleLaw

end BH

end Combine

section Placement
open QG.ScalarModel.Null
namespace BH
open QG.ScalarModel.BH
variable {c : Constants} {x : Realized c} {w : Field x}
variable {J : ℝ} {a : Pair J} {F : Barrier} {f : Factors x}
variable {B : BH.System w f J F} {i : Bool} {R κ : ℝ}

open RecordTape Page
namespace IdleLaw
open QG.ScalarModel.BH.IdleLaw

abbrev Live (B : BH.System w f J F) := {s : ScalarModel.BH.IdleLaw.Setting // activeKey B s}
structure Table (B : BH.System w f J F) where
  atKey : ∀ s : Live B, Opening B s.val
  resolution : ∃ C > (0:ℝ), ∀ s : Live B,
    let P := atKey s
    (∫ g, angle g^2*P.frame.χ g^2 ∂P.frame.μ) ≤ C/(Jp s.val:ℝ)^2
  codes : Pairwise fun s t => PartnerCode.Distinct (atKey s).ports (atKey t).ports
  size : ∃ C : ℝ, ∃ pairs : ℕ, ∀ s, (atKey s).ports.C ≤ C ∧ (atKey s).ports.pairs = pairs
  physical : ∀ q > (0:ℝ), ∀ l : ℕ, ∀ᶠ j in atTop, ∀ s : Live B, s.val.1 = j →
    let v := atKey s
    (∀ m, PartnerPorts.crosses s.val m → 1-v.ports.transmission m ≤ r j^(-q)) ∧
    PartnerComparison.Close v.transport v.initial v.turn (r j^l) (r j^(-q))
  dense : ∀ i, ∀ ε > (0:ℝ), ∀ᶠ j in atTop, ∀ s : Live B, s.val.1 = j →
    let d := (atKey s).d
    i ∈ d.list ∧ d.low ≤ ε ∧ 1/ε ≤ d.high ∧ 0 < d.x₀ ∧ d.x₀ ≤ ε ∧
      d.ε ≤ ε ∧ 4*Real.pi-d.rate ≤ ε
  bounds : ∀ n, ∀ ε > (0:ℝ), ∀ᶠ j in atTop, ∀ s : Live B, s.val.1 = j →
    let v := atKey s
    v.noSlots ≤ r j^(2+ε) ∧ v.orient ≤ dimension v.d v.initial ∧
      (∀ k, |iteratedDeriv n v.join.χ k| ≤ r j^((n:ℝ)+ε)) ∧
      tsupport v.join.χ ⊆ Set.Icc (r j^(-1-ε)) (r j^(-1+ε)) ∧
      ∀ i ∈ v.d.list, i.degree ≤ r j^ε

def activated (B : BH.System w f J F) (v : Table B) (s : ScalarModel.BH.IdleLaw.Setting) (u : ℝ) :=
  if h : activeKey B s then gamma (v.atKey ⟨s,h⟩) u else 0

variable {b : Radius} {p : Body.Calibration b}
structure Placement (M : Body.Assignment f p) (T : Table B) where
  Q : ℕ → Op x.H
  late : ∀ j, Body.project (Q j)
  apart : Pairwise (fun i j => Q i*Q j = 0)
  fullLate : ∀ j v, Q j v = LateRanges.lateBlock B.clock j v
  oldImage : LateRanges.OldImage M Q
  oldTrim : ∀ j v, Q j v = v → LateRanges.pastTrim B.clock j v →
    M.moving (f.occupied.symm v) = 0
  oldChains : BindingRanges.Moving oldImage
  sigma : ℕ → Spectral x.H (ScalarModel.BH.IdleLaw.Setting × ℝ)
  signs : ∀ j, ∀ v, Q j v = v → ∀ᵐ y ∂(sigma j).law v, y.1.1 = j
  A : ℕ → Op x.H
  root : ℕ → Op x.H
  D₀ : ℕ → Op x.H
  place : ∀ j, A j * Q j = A j ∧ ‖A j‖ ≤ 1 ∧ 0 ≤ root j ∧
    root j*root j = Q j-(A j).adjoint*A j ∧ (D₀ j).adjoint*D₀ j = Q j ∧
    (A j).adjoint*D₀ j = 0 ∧ ∀ v,
      allowed x (r j) (A j v) ∧ copyRange x (8*r j) (D₀ j v)
  second : ℕ → Op x.H
  complete : ∀ j v, second j v = A j v+D₀ j (root j v) ∧
    copyRange x (16*r j) (f.emission (second j v))
  laterVacancies : BindingRanges.LaterVacancies f D₀ second
  shifts : EmissionShift.Data laterVacancies A
  I : ℕ → Op x.H
  image : ∀ j v, I j v = f.occupied (f.emission (second j v))
  cosine : ℕ → Op x.H
  sine : ℕ → Op x.H
  angle : ∀ j, cosine j = (sigma j).bounded (fun y => ↑(Real.cos (activated B T y.1 y.2))) * Q j ∧
    sine j = (sigma j).bounded (fun y => ↑(Real.sin (activated B T y.1 y.2))) * Q j
  turn : ∀ j v w, f.clockRotation (Q j v + I j w) =
    cosine j v - sine j w + I j (sine j v + cosine j w)
  rest : ∀ v, (∀ j, Q j v = 0 ∧ (I j).adjoint v = 0) → f.clockRotation v = v
  originalImage : ∀ j v, f.emission (f.occupied.symm (Q j v)) = f.occupied.symm (Q j v)
  assigned : ∀ j v, x.J.symm (f.stopped (f.occupied.symm (Q j v))) =
    f.occupied.symm (cosine j v) + second j (sine j v)
end IdleLaw

end BH

end Placement

section Orbit
open QG.ScalarModel.Null
namespace BH
open QG.ScalarModel.BH
variable {c : Constants} {x : Realized c} {w : Field x}
variable {J : ℝ} {a : Pair J} {F : Barrier} {f : Factors x}
variable {B : BH.System w f J F} {i : Bool} {R κ : ℝ}

open RecordTape Page
namespace IdleLaw
open QG.ScalarModel.BH.IdleLaw
variable {b : Radius} {p : Body.Calibration b} {Y : Body.Assignment f p}
variable {T : Table B} (D : Placement Y T) {A : Occupation B} {h : R ≥ A.first}

variable (A : Occupation B) (i : Bool) (h : R ≥ A.first)
def actualAt (t : ℝ) := (A.cols i R h).atTime t
def late (j : ℕ) (t : ℝ) (v : Letters.E) :=
  D.Q j (lateInput f (actualAt A i h t v))
def component (j : ℕ) (t : ℝ) (v : Letters.E) :=
  let y := late D A i h j t v
  f.occupied.symm (D.cosine j y) + D.second j (D.sine j y)

/-- Propagate the original positive clock column from activation. In the
unwound chart this is translation by t − t_A, before any opening. -/
def translated (j : ℕ) (t : ℝ) (v : Letters.E) :=
  let d := B.clock
  let a := startTime B R
  let w := originalProjection B j (blockVector d j (actualAt A i h a v))
  let carrier := (d.join j).left.pull (d.data.C.bounded (forward 1 (t-a)))
  let shift := (d.join j).right.pull (d.line.P.bounded (forward 1 (clockSpeed d.s j*(t-a))))
  if active R j then f.binding.symm (f.placement.symm (d.put j (shift (carrier w)))) else 0

/-- Compare after the same ordinary preparation in the stopped identification,
including both endpoints of the physical wait. -/
def stoppedAt (t : ℝ) (v : Letters.E) :=
  f.stopped.symm (elapsed x t (f.stopped (ordinary x ((A.cols i R h).enter v))))

def translatedOrbit (t δ : ℝ) (m : ℕ) (v : Letters.E) :=
  let u := actualAt A i h t v
  let Y := translated A i h
  let old := fun j => f.occupied.symm (D.cosine j (Y j t v))
  let new := fun j => D.second j (D.sine j (Y j t v))
  (∃ y, HasSum (fun j => old j + new j) y ∧ graphSmall x (u-x.J y) δ) ∧
  (t ≤ Driven.loadTime R → ∃ y, HasSum old y ∧ graphSmall x (u-x.J y) δ) ∧
  ∀ l : Bool, t = Body.mark l*R^3 →
    x.F.energy.graphBound m (ordinary x u-stoppedAt A i h t v) δ

def orbit (t δ : ℝ) (m : ℕ) :=
  ∀ v, ‖v‖ ≤ 1 →
    let u := actualAt A i h t v
    translatedOrbit D A i h t δ m v ∧
    (∀ j, ContDiffAt ℝ m (fun b => D.sine j (late D A i h j b v)) t) ∧
    ∃ y, HasSum (fun j => component D A i h j t v) y ∧ graphSmall x (u-x.J y) δ ∧
    (t ≤ Driven.loadTime R → graphSmall x (u-f.stopped (ordinary x u)) δ) ∧
    ∀ j, active R j →
      let f := fun t => D.sine j (late D A i h j t v)
      ‖D.root j (iteratedDeriv m f t)‖ ≤ δ ∧ (t ≤ Driven.loadTime R → ‖f t‖ ≤ δ)

def outgoing (U : Iso Letters x.H) (t δ C : ℝ) (j m : ℕ) :=
  ∀ v, ‖v‖ ≤ 1 →
    let u := fun b => actualAt A i h b v
    let d := c.mass*C*R
    x.F.energy.P (Set.Icc 0 d) (U v) = U v ∧
    let error := fun b => ordinary x (u b)-x.F.free (c.length*b) (U v)
    ContDiffAt ℝ m error t ∧ ordinaryBound x (iteratedDeriv m error t) j δ ∧
    ∃ y z, Graph x.D.energy.operator (u t) y ∧ Graph x.F.energy.operator (ordinary x (u t)) z ∧
      ‖ordinary x y-z‖ ≤ c.mass*δ

/-- Inputs to both analyses are in ordinary coordinates. P selects the
original summand after the positive inverse, before the vacancy and the
nonempty residual test. The second comparison omits P. -/
structure Inverse (B : BH.System w f J F) (a : Inputs B)
    (i l : Bool) (R ε : ℝ) where
  aux : Hilbert
  H : Hilbert
  split : Split x.H aux H
  U : Iso x.H H
  prior : Iso x.H H
  comparison : ∀ v, prior v = U (ordinary x (f.stopped v))
  P : Op H
  vac : Op x.H
  annulus : Body.project vac ∧ ∀ v, vac v = v ↔ annulusEmpty x a.e v
  original : Body.project P ∧
    ∀ v, ‖P (U v)‖ = ‖activeClock B R (x.J v)‖
  Q : Op H
  flags : Q = split.left.pull (vac-QG.ScalarModel.outer x.o x.o)
  G : Spectral H Tag
  event : Set Tag
  successful : MeasurableSet event ∧ ∀ u, u ∈ event ↔ selected u ∧ active R u.1 ∧
    |shift u-origin B.Y i R| + |total u-B.Y.center i R| + ‖centre u‖ +
    R*|prompt u-Zstar B.Y i R| + |M u-Mstar B.Y i R| ≤ R^ε
  measurement : ∀ v,
    ‖G.P event (Q (P (U v)))‖^2 = Body.success B (.bare i l) R ε (x.J v)
  auxiliary : ∀ v, G.P event (Q (U v)) = G.P event (Q (prior v))

def pressure (B : BH.System w f J F) (a : Inputs B) :=
  ∀ i l, ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ᶠ R in atTop, Nonempty (Inverse B a i l R ε) ∧
    ∃ P, Body.pressureEffect B i l R ε P ∧
      1-ε ≤ (ev (actual B.pair w i R (Body.mark l*R^3)) P).re

end IdleLaw

end BH

end Orbit

section LabelLaw
open QG.ScalarModel.Null
namespace BH
open QG.ScalarModel.BH
variable {c : Constants} {x : Realized c} {w : Field x}
variable {J : ℝ} {a : Pair J} {F : Barrier} {f : Factors x}
variable {B : BH.System w f J F} {i : Bool} {R κ : ℝ}

open RecordTape Page
namespace IdleLaw
open QG.ScalarModel.BH.IdleLaw
variable {b : Radius} {p : Body.Calibration b} {Y : Body.Assignment f p}
variable {T : Table B} (D : Placement Y T) {A : Occupation B} {h : R ≥ A.first}

def medianMass (a : Inputs B) (v : x.H.E) (S : Set Space3) (m : ℝ) :=
  ∃ z : ∀ n, Spins n → Shell n → ℂ,
    (∀ n σ, positionWave c (fun k => x.F.wave n v k σ) (z n σ)) ∧
    HasSum (fun j =>
      let n := j+1
      ∑ σ : Spins n, ∑ h : Fin n → Bool,
        (∫ Q, ∫ y, if a.centre n σ h y Q ∈ S then ‖z n σ y‖^2 else 0
          ∂volume ∂a.rotations)/(2:ℝ)^n) m

def calibratedLabels (a : Inputs B) :=
  ∃ vac : Op x.H, Body.project vac ∧ (∀ v, vac v = v ↔ annulusEmpty x a.e v) ∧
    ∀ t v, ∀ j ≥ B.clock.s.floor, ∃ y, LineFibre B.clock j (blockVector B.clock j v) y ∧
      ∀ b z, (∃ k : ℤ, b = k*weight B.clock.s j ∧ 0 < b) →
        (∃ n : ℕ, z = n*B.clock.s.ζ j ∧ z ≤ 1/8) →
        ∀ E S, MeasurableSet E → MeasurableSet S →
        ∃ m : ℝ → ℝ, Integrable m ∧
          (∀ᵐ u ∂volume, medianMass a (vac (analysed B.clock B.Y.Z j b z y u)) S (m u)) ∧
          (B.Y.μ t v).real {l | selected l ∧ l.1 = j ∧ total l = b ∧ l.2.2.1 = z ∧
            shift l ∈ E ∧ centre l ∈ S} =
            ∫ u in {u | t-u ∈ E ∧ 3*Δ B.clock.s j < clockSpeed B.clock.s j*u}, m u

structure Chart (D : Placement Y T) where
  positive : ℕ → Op x.H
  initial : ℕ → Op x.H
  summand : ∀ j, Body.project (initial j) ∧ positive j * initial j = initial j ∧
    ∀ S, MeasurableSet S → Commute (positive j) ((D.sigma j).P S)
  halves : ∀ j, Body.project (positive j) ∧ ∀ v,
    D.Q j v = positive j v + mate x (positive j (mate x v)) ∧
    D.A j (mate x v) = mate x (D.A j v)
  source : ∀ j ≥ B.clock.s.floor, ∀ v,
    initial j (lateInput f v) =
      f.binding.symm (f.placement.symm (clockSector B j v))
  signs : ∀ j, ∀ v,
    D.cosine j (mate x v) = mate x (D.cosine j v) ∧
    D.sine j (mate x v) = mate x (D.sine j v)
  diagonal : ∀ j ≥ B.clock.s.floor, ∀ t v E, MeasurableSet E →
    ((D.sigma j).law (initial j (lateInput f v))).real E =
      (B.Y.μ t v).real {l | l.1 = j ∧ (key l,t-shift l) ∈ E}

variable {D} (L : Chart D)
theorem noAddedRecord (j : ℕ) (hj : B.clock.s.floor ≤ j) (v : x.H.E)
    (h : (B.clock.join j).left.pull (bandProject B.clock.data j) (blockVector B.clock j v) = 0) :
    L.initial j (lateInput f v) = 0 := by
  rw [L.source j hj, outsideOriginal B j v h, map_zero, map_zero]

def original (j : ℕ) (t : ℝ) (a : Letters.E) (A : Occupation B) (i : Bool) (h : R ≥ A.first) :=
  L.initial j (lateInput f (actualAt A i h t a))

def arrive (A : Occupation B) (i : Bool) (h : R ≥ A.first) (δ ε : ℝ) :=
  let a := B.pair
  let e := sourceEnd a i
  let m := atExhaustion a F i
  oldEntropy a F i e < 0.8 ∧ 0.8 < 4*Real.pi*m^2 ∧
  ∀ v, ‖v‖ = 1 →
    let t := startTime B R
    let μ := B.Y.μ t (actualAt A i h t v)
    1-δ ≤ μ.real {l | selected l ∧ active R l.1 ∧ ∃ h : activeKey B (key l),
      let P := T.atKey ⟨key l,h⟩
      |opens (key l)/R^3-e| + |stopped B (key l)/R-(1-m)| +
        |mass (key l) P.initial/R-m| ≤ ε ∧
      Real.log P.orient ≤ R^2*(oldEntropy a F i e+ε)}

end IdleLaw

end BH

end LabelLaw

section Interior
open QG.ScalarModel.Null
namespace BH
open QG.ScalarModel.BH
variable {c : Constants} {x : Realized c} {w : Field x}
variable {J : ℝ} {a : Pair J} {F : Barrier} {f : Factors x}
variable {B : BH.System w f J F} {i : Bool} {R κ : ℝ}

open RecordTape Page
namespace IdleLaw
open QG.ScalarModel.BH.IdleLaw
variable {b : Radius} {p : Body.Calibration b} {Y : Body.Assignment f p}
variable {T : Table B} (D : Placement Y T) {A : Occupation B} {h : R ≥ A.first}

variable {s : ScalarModel.BH.IdleLaw.Setting} (P : Opening B s)
def bodyPrice (m : ℕ) := mass s m + if threshold s < mass s m then P.d.partner else 0

structure Bodies (p : Body.Calibration b) (P : Opening B s) where
  C : ℝ
  τ : ℝ
  range : 1 < C ∧ τ ∈ Set.Ioc 0 (1/2048)
  axis : ∀ m, Fin (dimension P.d m) → x.H.E
  basis : ∀ m n j k, ⟪axis m j, axis n k⟫_ℂ = if (m,j.val)=(n,k.val) then 1 else 0
  empty : ∀ j, axis 0 j = x.o
  support : ∀ m > 0, ∀ j n, ∀ᵐ k ∂volume, ∀ σ, x.F.wave n (axis m j) k σ ≠ 0 →
    if threshold s < mass s m then incomingShell (c := c) p s (mass s m) τ C n k σ
    else smallBody (c := c) s n k σ
  singlet : ∀ m j, mass s m ≤ threshold s → Body.singlet x (axis m j)
  large : ∀ m, 0 < m → threshold s < mass s m →
    BodyPlacement.Large x p s P.d.partner (mass s m) τ C (axis m)
  low : ∀ m, 0 < m → mass s m ≤ threshold s → ∀ j, BodyPlacement.Low x s (axis m j)


structure Exit (P : Opening B s) where
  Z : Option ℕ → Op x.H
  resolve : (∀ i, Body.project (Z i)) ∧ Pairwise (fun i j => Z i*Z j = 0) ∧
    ∀ v, HasSum (fun i => Z i v) v
  dates : ∀ a : ℕ, (r s.1)^3 < (a:ℝ) → Z (some a) = 0
  bands : ExitBands.Data P.gates P.ports
  decode : ∀ a : ℕ, (a:ℝ) ≤ (r s.1)^3 → ∀ v,
    Z (some a) v = v ↔ ExitBands.Sector bands a v
  success : ∀ j,
    let v := P.walk.out (P.walk.body P.initial j x.o)
    ‖Z none v‖ ≤ r s.1^(-Real.log (Real.log (r s.1)))

def moving (E : Exit P) (j : ScalarModel.BH.IdleLaw.Slot) (b : ℝ) (a : Option P.partnerFrame.Index)
    (v : P.transport.K.E) :=
  match j with
  | .resident i m k =>
    if h : 0 < m ∧ k < dimension P.d m then
      (P.transport.body m ⟨k,h.2⟩ a).adjoint (P.transport.ongoing P.turn b i v)
    else 0
  | .departed i outcome =>
    if a.isSome then 0
    else x.F.free (c.length*b) (E.Z outcome (P.transport.lastSector P.turn b i v))

def joinBody (W : Bodies p P) (z : ScalarModel.BH.IdleLaw.Slot) (v y : x.H.E) :=
  match z with
  | .resident _ m k => if h : k < dimension P.d m then
      ∀ f, Amplitude f → ⟪x.F.expVec f,y⟫_ℂ =
        ⟪x.F.expVec f,W.axis m ⟨k,h⟩⟫_ℂ * ⟪x.F.expVec f,v⟫_ℂ
    else y = 0
  | .departed _ _ => y = v

end IdleLaw

end BH

end Interior

section Emission
open QG.ScalarModel.Null
namespace BH
open QG.ScalarModel.BH
variable {c : Constants} {x : Realized c} {w : Field x}
variable {J : ℝ} {a : Pair J} {F : Barrier} {f : Factors x}
variable {B : BH.System w f J F} {i : Bool} {R κ : ℝ}

open RecordTape Page
namespace IdleLaw
open QG.ScalarModel.BH.IdleLaw
variable {b : Radius} {p : Body.Calibration b} {Y : Body.Assignment f p}
variable {T : Table B} (D : Placement Y T) {A : Occupation B} {h : R ≥ A.first}

variable {s : ScalarModel.BH.IdleLaw.Setting} (P : Opening B s)

def residentCut (_P : Opening B s) (v : x.H.E) :=
  ∀ n, ∀ᵐ k ∂volume, x.F.wave n v k ≠ 0 →
    (n:ℝ) ≤ r s.1^(17/8:ℝ) ∧ |Body.energy c k-stopped B s| ≤ r s.1^(1/4:ℝ)

abbrev RecoilSpace (H : Hilbert) := Lp H.E 2 (volume : Measure Four)

/-- Unitary extension of the signed transform from integrable L² inputs.
Only the product L² class of the guarded field is needed below. -/
structure RecoilTransform (H : Hilbert) where
  fourier : RecoilSpace H ≃ₗᵢ[ℂ] RecoilSpace H
  kernel : ∀ u : RecoilSpace H, Integrable (⇑u) →
    ∀ᵐ p ∂(volume : Measure Four), fourier u p = recoilFourier (H := H) u p.1 p.2

structure Feed (p : Body.Calibration b) (P : Opening B s) where
  bodies : Bodies p P
  sections : OldSource.Sections x P.frame
  admission : PartnerEntry.Admission P.axes sections
  partner : PartnerBody.Data x p P.d P.partnerFrame bodies.τ bodies.C bodies.axis bodies.large
  recoil : RecoilTransform x.H
  E : Exit P
  precut : Precut.Data x B.H s P.radial (stopped B s) (B.designs.design s.2.1).list
  whole : x.H.E →L[ℂ] RecoilSpace x.H
  divide : Split x.H x.H x.H
  old : Fin P.orient → x.H.E →L[ℂ] RecoilSpace x.H
  complementary : ∀ j v w, ∀ᵐ q ∂volume,
    ⟪w,old j v q⟫_ℂ = ⟪divide.pair (sections.pre (ket j)) w,whole v q⟫_ℂ
  frozen : ∀ j v, ∀ᵐ q ∂volume, residentCut P (precut.apply (old j v) q)
  switch : ∀ v, (∑ j, ‖old j v‖^2) ≤ ‖v‖^2
  stored : ScalarModel.BH.IdleLaw.Slot → P.partnerFrame.Index → Op x.H
  pack : ScalarModel.BH.IdleLaw.Slot → Op x.H
  permitted : ScalarModel.BH.IdleLaw.Slot → Op x.H
  before : ∀ z v, PostCut.Before x s bodies.C z.amount v (permitted z v)
  vacant : ∀ a m j v, 0 < m →
    BodyPlacement.Vacant x (permitted (.resident a m j) v)
      (BodyPlacement.occupiedBands s (mass s m) bodies.C)
  cuts : ∀ z v,
    if threshold s < mass s z.amount then
      BodyPlacement.HighTravel x s bodies.C (permitted z v)
    else BodyPlacement.LowRest x s (pack z v)
  high : ∀ a m (j : Fin (dimension P.d m)), 0 < m → threshold s < mass s m →
    let z := ScalarModel.BH.IdleLaw.Slot.resident a m j.val
    stored z partner.slice = pack z ∧
    ∀ l, ‖stored z l‖ ≤ 1 ∧ ∀ v f, Amplitude f →
      ⟪x.F.expVec f,stored z l v⟫_ℂ =
        ⟪x.F.expVec f,partner.axis m j l⟫_ℂ * ⟪x.F.expVec f,permitted z v⟫_ℂ
  level : ∀ z, Body.project (permitted z) ∧ ‖pack z‖ ≤ 1 ∧
    ∀ v, ∃ w, joinBody P bodies z (permitted z v) w ∧
      PostCut.After x s z.amount w (pack z v)

variable {P} (G : Feed p P)
def seed (g : Mat3) (a : PartnerFrame.Signs) (j : Fin P.orient) :=
  PartnerEntry.seed G.admission P.transport g a (ket j)

def travelling (v : x.H.E) (g : Mat3) (a : PartnerFrame.Signs) (z : ScalarModel.BH.IdleLaw.Slot)
    (l : Option P.partnerFrame.Index) (q : Four) :=
  let u := q.1
  let b := u - opens s
  ∑ j, let old := OldSource.fly x u (G.precut.apply (G.old j v) q)
       let new := P.axes.rotate g a (moving P G.E z b l (seed G g a j))
       P.join.mix b (P.join.joint.pair old new)

def Feed.place (z : ScalarModel.BH.IdleLaw.Slot) (l : Option P.partnerFrame.Index) : Op x.H :=
  if PartnerWalk.legal s z.amount l then
    match l with
    | none => G.pack z
    | some a => G.stored z a
  else 0

/-- Sum coherent body components before the common translation. -/
def fieldContinued (v : x.H.E) (g : Mat3) (a : PartnerFrame.Signs) (z : ScalarModel.BH.IdleLaw.Slot) (q : Four) :=
  restore x 0 q.2 (∑ l, G.place z l (travelling G v g a z l q))

def clockRadial (P : Opening B s) (z : ScalarModel.BH.IdleLaw.Slot) (e : PartnerFrame.Signs) (f : Wave) (ζ : ℝ) (y : Shape41) :=
  let Q := fun w : Wave => ∑ j, waveGram (P.packed.key j) w • P.packed.key j
  match z with
  | .resident axis _ _ => P.polygonShapes.liveWave axis e (Q f) ζ y
  | .departed axis a => clockLeave P.d a ζ * Q f ζ * P.polygonShapes.spent axis e a y

def waveCoefficient (w : x.H.E) (u : RecoilSpace x.H) (k : Space3) : Wave :=
  fun η => if ‖k‖ ≤ r s.1^(3/4:ℝ) then ⟪w,G.recoil.fourier u (η,k)⟫_ℂ else 0

def polygonMeasure (μ : Measure Mat3) : Measure (Mat3 × Space3 × ℝ × Shape41) :=
  μ.prod (volume.prod (volume.prod volume))

structure PolygonRead (P : Opening B s) where
  view : ScalarModel.BH.IdleLaw.Slot → x.H.E →L[ℂ] Lp x.H.E 2 (polygonMeasure P.frame.μ)
  focus : Op x.H
  total : ∀ v, HasSum (fun z => ‖view z v‖^2) (‖focus v‖^2)
  projection : Body.project focus
  part : ScalarModel.BH.IdleLaw.Slot → Op x.H
  parts : (∀ z, Body.project (part z)) ∧ Pairwise (fun z z' => part z * part z' = 0) ∧
    ∀ v, HasSum (fun z => part z v) (focus v)
  physical : PolygonView.Identifies P.polygonChart focus part
    (fun z v g P ζ y => view z v (g,P,ζ,y))
  resolve : ∀ v, focus v = v → ∀ S : Set Four, MeasurableSet S →
    HasSum (fun n => ∫ k : Shell n, ∑ j : Spins n,
      if (carrierE c (r s.1) k j,carrierP c (r s.1) k j) ∈ S
      then ‖x.F.wave n v k j‖^2 else 0)
    (∑' z, ∫ g, ∫ k, ∫ ζ, ∫ y,
       if (ζ,k) ∈ S then ‖view z v (g,k,ζ,y)‖^2 else 0
       ∂volume ∂volume ∂volume ∂P.frame.μ)

def places (J : PolygonRead P) (v y : x.H.E) :=
  J.focus y = y ∧ ∀ z, ∀ᵐ g ∂P.frame.μ,
    ∃ u : PartnerFrame.Signs → RecoilSpace x.H,
      (∀ a, ⇑(u a) =ᵐ[volume] fieldContinued G v g a z) ∧
      ∀ w, ∀ᵐ k ∂volume, ∀ᵐ ζ ∂volume, ∀ᵐ y' ∂volume,
        ⟪w,J.view z y (g,k,ζ,y')⟫_ℂ =
          ∑ e : PartnerFrame.Signs, ∑ b : Bool, PartnerEntry.scalarFourier e b *
            clockRadial P z e (waveCoefficient G w (u (e.1,b)) k) ζ y'

structure Link (D : Placement Y T) (L : Chart D) where
  input : Inputs B
  angle : OpeningAngle.Data input (activeKey B) (activated B T) L.positive D.cosine D.sine D.sigma
  source : ∀ s : Live B, Feed p (T.atKey s)
  copies : ∀ s : Live B, EmissionSpace.Copies p (T.atKey s).initial
    (source s).bodies.τ (source s).bodies.C (T.atKey s).d (T.atKey s).polygonShapes D.shifts.IZ
  enclosure : ∀ k j v, D.shifts.source.level k (j,true) v = v ↔
    v ∈ closure (Submodule.span ℂ
      {w | ∃ s : Live B, s.val.1 = j ∧ w ∈ (copies s).generators k} : Set x.H.E)
  distinct : ∀ k, Pairwise fun s t => ∀ v ∈ (copies s).generators k,
    ∀ w ∈ (copies t).generators k, ⟪v,w⟫_ℂ = 0
  cover : ∀ᶠ j in atTop, ∀ s : Live B, s.val.1 = j →
    let P := T.atKey s
    TravelHeight.Covers P.d P.initial P.join.χ (source s).bodies.C
  bodyBandScale : ∀ ε > (0:ℝ), ∀ᶠ j in atTop, ∀ s : Live B, s.val.1 = j →
    (source s).bodies.C ≤ r j^ε
  bodyInterior : ∀ σ > (0:ℝ), ∀ q > (0:ℝ), ∀ l : ℕ, ∀ᶠ j in atTop,
    ∀ s : Live B, s.val.1 = j → ∀ m, σ*r j ≤ mass s.val m →
      threshold s.val < mass s.val m → mass s.val m ≤ 2*s.val.2.1 →
      BodyPlacement.InteriorGraph x ((source s).bodies.axis m)
        (dagger b.b * mass s.val m) (r j^(1/4:ℝ)) (r j^(-q)) l
  storedInterior : ∀ σ > (0:ℝ), ∀ q > (0:ℝ), ∀ l : ℕ, ∀ᶠ j in atTop,
    ∀ s : Live B, s.val.1 = j → ∀ m, σ*r j ≤ mass s.val m →
      threshold s.val < mass s.val m → mass s.val m ≤ 2*s.val.2.1 →
      (source s).partner.interior m
        (dagger b.b * mass s.val m) (r j^(1/4:ℝ)) (r j^(-q)) l
  sections : ∀ R (hR : 0 < R) (s : Live B),
    OldSource.Labelled input R hR (source s).sections
  induced : ∀ R (hR : 0 < R) (s : Live B), BH.active R s.val.1 →
    EntryFrame.Induced (source s).admission (sections R hR s)
  labelled : ∀ (s : Live B) (hr : 0 < r s.val.1),
    FrozenField.Chart (sections (r s.val.1) hr s) (source s).divide
  sameLabels : ∀ (s : Live B) hr R (hR : 0 < R), BH.active R s.val.1 → ∀ w z,
    let E := sections R hR s
    (labelled s hr).read ((source s).divide.pair w z) =ᵐ[(input.released.placement (r s.val.1)).labelMeasure]
      fun q => E.split.pair (E.labels w q) z
  frozenField : ∀ (s : Live B) (hj : B.clock.s.floor ≤ s.val.1) hr v,
    let j := s.val.1
    let u := (D.sigma j).P ({s.val} ×ˢ Set.univ) (L.positive j v)
    let C := input.released.completed j hj
    (labelled s hr).lift ((source s).whole u) =ᵐ[OldSource.measure input (r j)]
      fun q => FrozenField.optical input j q.1 (C.positive true (OpeningAngle.block B j u) q)
  constantChart : ∀ s v,
    let k := s.val.1
    let u := (D.sigma k).P ({s.val} ×ˢ Set.univ) (L.positive k v)
    ‖(source s).whole u‖ = ‖u‖ ∧ ∀ I : Set ℝ, MeasurableSet I →
      ⇑((source s).whole ((D.sigma k).P (Set.univ ×ˢ I) u)) =ᵐ[volume]
        fun q => if q.1 ∈ I then (source s).whole u q else 0
  opening : ∀ s j v,
    let k := s.val.1
    let select := (D.sigma k).P ({s.val} ×ˢ Set.univ)
    (fun q => (source s).old j (select (L.positive k (D.sine k v))) q) =ᵐ[volume]
      fun q => Real.sin (gamma (T.atKey s) q.1) • (source s).old j (select (L.positive k v)) q
  image : ∀ s : Live B, PolygonRead (T.atKey s)
  separate : Pairwise fun s t => (image s).focus * (image t).focus = 0
  action : ∀ j v, L.positive j v = v →
    ∃ y : Live B → x.H.E,
      HasSum y (D.A j v) ∧ ∀ s,
        let u := (D.sigma j).P ({s.val} ×ˢ Set.univ) v
        places (source s) (image s) u (y s)

/-- Total loss through the complementary and translating cuts, including
the guarded input and every requested derivative of the opened column. -/
def precutLoss {D : Placement Y T} {L : Chart D} (N : Link D L)
    (A : Occupation B) (i : Bool) (h : A.first ≤ R) (t δ : ℝ) (k : ℕ) : Prop :=
  ∀ v : Letters.E, ‖v‖ ≤ 1 →
    (∑' s : Live B,
      let j := s.val.1
      let a := (D.sigma j).P ({s.val} ×ˢ Set.univ) (L.positive j
        (iteratedDeriv k (fun u => D.sine j (late D A i h j u v)) t))
      let G := N.source s
      let kept := fun q : Four => ∑ l,
        G.divide.pair (G.sections.pre (ket l)) (G.precut.apply (G.old l a) q)
      OldSource.l2Error volume kept (G.whole a) ^ 2) ≤ ENNReal.ofReal (δ^2)

/-- Compare the coherent old column before multiplication by the opening
sine. The error includes every setting and is on the full incident span. -/
def oldArrival {D : Placement Y T} {L : Chart D} (N : Link D L)
    (A : Occupation B) (i : Bool) (h : A.first ≤ R) (t δ : ℝ) : Prop :=
  let hR : 0 < R := (zero_lt_one.trans A.floor).trans_le h
  (∀ s : Live B, BH.active R s.val.1 → (N.sections R hR s).physical t) ∧
  ∀ v : Letters.E, ‖v‖ ≤ 1 →
    let actual := actualAt A i h t v
    (∑' s : Live B,
      let k := s.val.1
      let a := (D.sigma k).P ({s.val} ×ˢ Set.univ) (L.positive k (late D A i h k t v))
      let reached := OldSource.reconstruct (N.sections R hR s) (fun j q => (N.source s).old j a q)
      let expected := fun p => if BH.active R k then OldSource.actual N.input R hR s.val t actual p else 0
      OldSource.l2Error (OldSource.measure N.input R) reached expected ^ 2) ≤ ENNReal.ofReal (δ^2)

end IdleLaw

end BH

end Emission

section EnergyRead
open QG.ScalarModel.Null
namespace BH
open QG.ScalarModel.BH
variable {c : Constants} {x : Realized c} {w : Field x}
variable {J : ℝ} {a : Pair J} {F : Barrier} {f : Factors x}
variable {B : BH.System w f J F} {i : Bool} {R κ : ℝ}

open RecordTape Page
namespace IdleLaw
open QG.ScalarModel.BH.IdleLaw
variable {b : Radius} {p : Body.Calibration b} {Y : Body.Assignment f p}
variable {T : Table B} (D : Placement Y T) {A : Occupation B} {h : R ≥ A.first}

variable {D} {L : Chart D} (N : Link D L)
def interior (a : Pair J) (F : Barrier) (i : Bool) (δ : ℝ) :=
  Set.Icc (sourceEnd a i+δ) (extinction a F i-δ)

def levelWeight {s : ScalarModel.BH.IdleLaw.Setting} {P : Opening B s} (G : PolygonRead P) (v : x.H.E)
    (m : ℕ) (S : Set Four) :=
  ∑' z : ScalarModel.BH.IdleLaw.Slot, if z.amount = m then
    ∫ g, ∫ k, ∫ ζ, ∫ y, if (ζ,k) ∈ S then ‖G.view z v (g,k,ζ,y)‖^2 else 0
       ∂volume ∂volume ∂volume ∂P.frame.μ else 0

def priceWindow (R : ℝ) (s : Live B) (P : Opening B s.val) (m : ℕ) :=
  BH.active R s.val.1 ∧ (m:ℝ) ≤ R^5 ∧ bodyPrice P m ∈ Set.Icc 0 (R^5)

/-- Charge only a whole occupied level on an active dyad. The successful
part has the same clock particles at the apparatus and dyad cutoffs. -/
def detector (R : ℝ) (s : Live B) (v : x.H.E) :=
  ∀ n, ∀ᵐ k ∂volume, ∀ i, x.F.wave n v k i ≠ 0 →
    (n:ℝ) ≤ R^5 ∧ Body.energy c k ≤ R^5 ∧ goodClock c R k i ∧
    clockParticles c R k i = clockParticles c (r s.val.1) k i ∧
    carrierE c R k i ∈ Set.Icc 0 (R^5) ∧ ‖carrierP c R k i‖ ≤ R^5

structure Balance (N : Link D L) (R : ℝ) where
  H : Hilbert
  V : Iso x.H H
  before : Op H
  atom : Live B → ℕ → Op H
  after : Op H
  alternatives : Body.project before ∧ Body.project after ∧ before*after = 0 ∧
    (∀ l m, Body.project (atom l m)) ∧
    ∀ v, HasSum (fun l => ∑' m, atom l m v) (after v)
  distinct : Pairwise fun i j : Live B × ℕ => atom i.1 i.2 * atom j.1 j.2 = 0
  levels : ∀ l v, Summable (fun m => atom l m v)
  clock : Spectral H Four
  keep : Live B → Op x.H
  window : ∀ s, Body.project (keep s) ∧ ∀ v, keep s v = v ↔
    (N.image s).focus v = v ∧ detector R s v
  rejected : ∀ s m, ¬priceWindow R s (T.atKey s) m → atom s m = 0
  follows : ∀ s m, priceWindow R s (T.atKey s) m → ∀ S, MeasurableSet S → Commute (atom s m) (clock.P S) ∧
    ∀ v, ‖clock.P S (atom s m (V v))‖^2 = levelWeight (N.image s) (keep s v) m S
  ζ : Op H
  actual : ζ = clock.bounded (fun y => ↑(max 0 (min (R^5) y.1))) * after
  η : Op H
  level : Op H
  hard : Op H
  old : Op H
  waves : Op H
  grid : Op H
  read : (∀ U ∈ [η,level,waves,grid,ζ], projectBetween U after (R^5)) ∧
    (∀ U ∈ [hard,old], projectBetween U before (R^5)) ∧
    ∀ U ∈ [η,level,hard,old,waves], ∀ T ∈ [η,level,hard,old,waves], Commute U T
  failure : Body.project (1-before-after) ∧
    ∀ U ∈ [η,level,waves,grid,ζ,hard,old], U*(1-before-after) = 0
  assigned : ∀ s m, priceWindow R s (T.atKey s) m → level * atom s m = bodyPrice (T.atKey s) m • atom s m ∧
    ‖(η-ζ)*atom s m‖ ≤ 2*r s.val.1^(-1/2:ℝ) ∧
    (m = 0 → (η-ζ)*atom s m = 0)
  original : ∀ v, before (V v) = V v →
    hard (V v) = V (B.prices.hard.bounded (fun y => ↑(min (R^5) (max 0 y))) v) ∧
    old (V v) = V ((B.prices.travelling R).bounded (fun y => ↑(min (R^5) (max 0 y))) v)
  empty : Op H
  released : ∀ v, HasSum (fun s => atom s 0 v) (empty v)
  onEmpty : ∀ v, empty (V v) = V v →
    (waves+ζ) (V v) = V (x.F.energy.bounded (fun y => ↑(min (R^5) (max 0 (y/c.mass)))) v)
  vacancy : ∀ n, ∀ v, (∀ᵐ k ∂volume, ∀ j, x.F.wave n v k j ≠ 0 → goodClock c R k j) →
    (∀ m, m ≠ n → x.F.wave m v =ᵐ[volume] 0) → before (V v) = 0

variable {N} (E : Balance N R)
def Balance.missed := 1-E.before-E.after

theorem Balance.high (s : Live B) (m : ℕ) (h : R^5 < bodyPrice (T.atKey s) m) :
    E.atom s m = 0 :=
  E.rejected s m fun ok => h.not_ge ok.2.2.2

def Balance.sum := E.hard + E.old + E.level + E.η + E.waves
def Balance.left := E.hard + E.level + E.ζ * (E.after-E.empty)
def Balance.sent := E.old + E.waves + E.ζ * E.empty

def energyTest (A : Occupation B) (i : Bool) (h : R ≥ A.first) (t tcol δ ε q C : ℝ) :=
  let y := t/R^3
  let a := B.pair
  let late := tcol ≤ t
  ∀ v, ‖v‖ = 1 →
    let u := actualAt A i h t v
    let w := E.V (ordinary x u)
    ‖E.missed w‖ ≤ R^(-q) ∧
    (∃ y, Graph x.D.energy.operator u y ∧
      ‖E.missed ((c.mass)⁻¹ • E.V (ordinary x y))‖ ≤ R^(-q)) ∧
    appliedCharge E.V u E.sum 1 (if late then R^(-q) else (Real.log R)^(-2+ε)) ∧
    appliedCharge E.V u (E.hard+E.old+E.level+E.ζ+E.waves) 1
      (if late then R^(-q) else (Real.log R)^(-2+ε)+4*R^(-1/2:ℝ)) ∧
    squares E.left w (R*z a F i y) + squares E.sent w (R*(1-z a F i y)) ≤ ε*R ∧
    appliedCharge E.V u (E.level+E.η+E.grid) (E.after-E.empty)
      (if y ∈ interior a F i δ then C/(R*Real.log R^2) else R^(-1/2+ε)) ∧
    (∫⁻ p, ENNReal.ofReal ‖p.2‖^2 ∂E.clock.law (E.after w)) ≤
      ENNReal.ofReal ((if y ∈ interior a F i δ then R^ε else R^(2/5+ε))^2) ∧
    (late → ‖(1-E.empty) w‖ ≤ R^(-q))

theorem once (v : E.H.E) (h : E.empty v = v) :
    E.sent v = E.old v + E.waves v + E.ζ v := by
  simp [Balance.sent, h]

end IdleLaw

end BH

end EnergyRead

end QG.Canonical
