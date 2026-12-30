import QG.ScalarModel.BlackHoles.MassLoss
import QG.Canonical.BlackHoles.Pressure
import QG.Canonical.BlackHoles.Incoming
import QG.Canonical.BlackHoles.MassClock
import QG.Canonical.BlackHoles.PressureRegion
import QG.Canonical.BlackHoles.TrialFamily
import QG.Canonical.BlackHoles.OpticalGeometry
import QG.Canonical.BlackHoles.Aperture
import QG.Canonical.BlackHoles.PortFamily
import QG.Canonical.BlackHoles.LapseDomain
import QG.Canonical.BlackHoles.BareCut
import QG.Canonical.BlackHoles.ClockEntry

/-! Volume IV · Exterior wave equations, currents and the comparison of subtracted
covariances. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal ComplexOrder ComplexConjugate
open scoped Classical Matrix.Norms.Frobenius
namespace QG.Canonical
open QG.ScalarModel

section Retarded
open QG.ScalarModel.Null
namespace BH
open QG.ScalarModel.BH
variable {c : Constants} {x : Realized c} {w : Field x}

variable {d : Taper} (S : Static d)

structure Trial (S : Static d) (l : Tag) where
  m : ℝ → ℝ
  η : ℝ → ℝ
  t : ℝ → ℝ
  start : ℝ
  turn : ℝ → ℝ
  pre : start < -1 ∧ η 0 = 0 ∧ step turn (-1) 0 ∧
    (∀ j : ℕ, ContDiff ℝ j m) ∧ ∀ z, 0 < m z ∧ (η z ≤ -1 → m z = M l) ∧
      HasDerivAt η (m z)⁻¹ z ∧ t (η z) = z ∧ η (t z) = z
  patch : Set Plane
  domain : IsOpen patch ∧ ∀ z, η z ∈ Set.Icc start (η (M l*(last l+2))) →
    ∀ x ∈ Set.Ioc d.collar d.D, (z,x*m z) ∈ patch
  u : Plane → Plane
  mark : ℝ → ℝ
  speed : Radial
  B : Radial
  density : ℝ → ℝ
  polar : smoothDensity density (d.collar/3) (2*d.collar/3)
  ray : ∀ q : Plane, q.2 ∈ Set.Ioc d.collar d.D → q.1 ∈ Set.Icc start (η (M l*(last l+2))) →
    pos m (u q) = q.2 ∧ (q.2 = d.D → (u q).1 = t q.1) ∧ 0 < B q ∧
    chartMetric (background S m) u q = B q • !![-2*speed q, 1; 1,0]
  prior : ∀ σ ∈ Set.Icc start (-1), mark σ = t σ - t start
  trace : Incoming.Trace S l m η t mark start
  coordinates : TrialFamily.RayChart S m η t u start (η (M l*(last l+2)))
  rayPatch : Set.MapsTo u (TrialFamily.source d start (η (M l*(last l+2)))) patch
  staticReturn : TrialFamily.StaticReturn trace
  free : ∀ p ∈ Incoming.exterior d l m η, start < η p.1 → p ∈ patch

variable {l : Tag} {S} (h : Trial S l)
def waveEquation (Ψ : ScalarModel.BH.Modes) :=
  ∀ i ∈ d.list, ∀ k > 0,
    let E := potential d.ζ i.1 i.2 (background S h.m) Prod.snd
    let ψ := Ψ i k ∘ h.u
    (∀ n : ℕ, ContDiffOn ℝ n (Ψ i k) h.patch) ∧
    ∀ q : Plane, q.2 ∈ Set.Ioc d.collar d.D →
      q.1 ∈ Set.Icc h.start (h.η (M l*(last l+2))) →
        fderiv ℝ (Xderiv h.speed ψ) q (0,1) = (h.B q * E (h.u q)/2) • ψ q ∧
        (q.2 = d.D → Xderiv h.speed ψ q = deriv h.mark q.1 • jin k (h.mark q.1)) ∧
        (q.1 = h.start → ψ q = if i.1 = .polar then polarJoin (M l) i.2 h.density k q.2
          else shock (M l) i.2 k q.2)

def outCurrent (Ψ : ScalarModel.BH.Modes) (i : Multiplet) (k σ : ℝ) :=
  let q := (σ,d.D)
  (-h.speed q) • fderiv ℝ (Ψ i k ∘ h.u) q (0,1)

def ρ (u : ℝ) := h.m (M l*u)/M l

structure Currents (h : Trial S l) where
  Ψ : ScalarModel.BH.Modes
  propagation : waveEquation h Ψ
  N : Excess
  A : ∀ i ∈ d.list, subtractVacuum (outCurrent h Ψ i) (N i)
  angle : ℝ → ℝ
  θ : ℝ → ℝ
  turnOn : step θ 1 2 ∧ ∀ v, angle v = Real.pi/2 * θ (v/K l) * θ ((last l-v)/K l)
  excess : Excess
  splice : ∀ i ∈ d.list, subtractVacuum (fun k v =>
    (ρ h v)⁻¹ • outCurrent h Ψ i k (h.η (M l*v))) (excess i)
  apertureSigns : ∀ k, 0 ≤ d.σ k ∧ 0 ≤ d.cosPort k
  pressure : Plane → Stress
  continuation : Incoming.Continuation h.trace h.u Ψ
  retarded : Incoming.Retarded S l h.m h.η h.start h.u h.speed h.B Ψ
  region : PressureRegion.postRest l d h.m ⊆ h.patch
  reading : PointSplit.MovingPressure S h.m (PressureRegion.postRest l d h.m) Ψ pressure

variable {h}

def Currents.ports (_ : Currents h) := PortFamily.completion d

theorem Currents.loss (A : Currents h) (i : Multiplet) (k : ℝ) :
    (A.ports i k).transpose * A.ports i k = 1 ∧ A.ports i (-k) = A.ports i k ∧
    (fun j => A.ports i k j 0) = ![amplitudeOpen d i k,d.σ k*Real.cos (d.angle i),d.cosPort k] :=
  PortFamily.completion_loss d i k

theorem Currents.ports_smooth (A : Currents h) (i : Multiplet) (n : ℕ) (r a : Fin 3) :
    ContDiff ℝ n (fun k => A.ports i k r a) :=
  PortFamily.completion_smooth d i n r a

end BH

end Retarded

section Response
open QG.ScalarModel.Null
namespace BH
open QG.ScalarModel.BH
variable {c : Constants} {x : Realized c} {w : Field x}
variable {d : Taper} {S : Static d} {l : Tag} {h : Trial S l}

variable (A : Currents h)
/-- Volume IV · The affine z vacuum is also affine in v = z/M. Restore both current factors
dv/dσ = ρ before reading the power. -/
def powerIn (σ : ℝ) :=
  let v := h.t σ / M l
  ρ h v ^ 2 * ∑ i ∈ d.list, (multiplicity i:ℝ)*(A.excess i v v).re

def spliced (i : Multiplet) (v u : ℝ) :=
  let switch : ℝ := if v = u then (deriv A.angle v)^2/(8*Real.pi)
    else (1-Real.cos (A.angle v-A.angle u))/(4*Real.pi*(v-u)^2)
  (Real.sin (A.angle v)*Real.sin (A.angle u)) • A.excess i v u + (switch:ℂ)

def timeKernel (q : ℝ → ℝ) (i : Multiplet) (v u : ℝ) :=
  let f := fun t => q t * apertureImpulse d i t
  ∫ p : Plane, f (v-p.1)*conj (f (u-p.2))*spliced A i p.1 p.2

def signedRate (q : ℝ → ℝ) (v : ℝ) :=
  ∑ i ∈ d.list, (multiplicity i:ℝ) *
    (Complex.I*deriv (fun y => timeKernel A q i y v) v).re

def jN := signedRate A 1
def releaseAngle (χ : ℝ → ℝ) (U v : ℝ) :=
  Real.pi/2*(χ (v/K l) + (1-χ (v/K l))*A.θ ((U-v)/K l))
def msharp (cut : ℝ → ℝ) (U : ℝ) :=
  M l - (∫ v in Set.Ioi (0:ℝ),
    Real.sin (Real.pi/2*A.θ ((U-v)/K l)) ^ 2 * signedRate A cut v)/M l

/-- Compare the two covariances with the same local σ singularity
removed. The separated error still uses the earlier shock distance
and the later mass. -/
def covarianceBounds (early : ℝ) (B : ℕ → ℝ) (c₀ : ℝ) (orders : Set ℕ) :=
  let stamps := Set.Icc early (h.η (M l*last l))
  ∀ i ∈ d.list, ∀ t ∈ stamps, ∀ u ∈ stamps, t ≤ u →
    let a := u-t
    let E := Real.exp (-c₀*(t-h.start))*Real.log (2+a)/(1+a)
    let m₂ := h.m (h.t u)^2
    let diff := fun p : Plane => A.N i p.1 p.2 - frozen d i (p.1-p.2)
    (a ≤ 1 → ∀ j ∈ orders, ContDiffAt ℝ j diff (t,u) ∧
      ‖iteratedFDeriv ℝ j diff (t,u)‖ ≤ B j/m₂) ∧
    (1 ≤ a → ‖A.N i t u‖ ≤ B 0*((1+a)^(-2:ℤ)+E) ∧
      ‖diff (t,u)‖ ≤ B 0*(m₂⁻¹/(1+a)+E))

def regularResponse (early : ℝ) (B : ℕ → ℝ) (c₀ : ℝ) :=
  let m := M l
  let stamps := Set.Icc early (h.η (m*last l))
  (∀ v ∈ Set.Icc 0 (last l), ρ h v ∈ Set.Icc 0.97 (1+B 0/m^2) ∧
    ∀ i : ℕ, 0 < i → |iteratedDeriv i (ρ h) v| ≤ B i/m^2) ∧
  (∀ t ∈ stamps, |powerIn A t - statRate d| ≤ B 0/(h.m (h.t t))^2) ∧
  covarianceBounds A early B c₀ Set.univ

/-- Volume IV · One common output bound for each requested jet, uniform over the admissible
inputs and their entire late intervals. -/
def trialEstimates (early c₀ : ℝ) (J : TrialFamily.JetPlan) :=
  (∀ t ∈ Set.Icc early (h.η (M l*last l)), ∀ j ≤ J.output,
    let error := fun u => powerIn A u - statRate d
    ContDiffAt ℝ j error t ∧ |iteratedDeriv j error t| ≤ J.cost j/(h.m (h.t t))^2) ∧
  covarianceBounds A early J.cost c₀ (Set.Iic J.output)

structure Feedback (A : Currents h) where
  D : ℝ
  delayMargin : 8 < D
  p : ℝ → ℝ
  prompt : step (fun t => 1-p t) (1/4) (1/2)
  cut : ℝ → ℝ
  shorten : step (fun t => 1-cut t) (K l/8) (K l/4)
  β : ℝ → ℝ
  ramp : step β (8*K l) ((8+D)*K l) ∧ ∀ t, deriv β t ≤ 2/(D*K l)
  pilot : Trial S l
  pilotWave : Currents pilot
  start : ℝ → ℝ
  own : start = pilot.m
  common : pilot.start = h.start ∧ pilot.turn = h.turn ∧
    pilot.density = h.density ∧ pilotWave.θ = A.θ ∧ pilotWave.ports = A.ports
  f : ℝ → ℝ
  initial : smoothDensity f 1 2 ∧
    (∀ z, pilot.η z ≤ -1 → start z = M l) ∧
    ∀ z, -1 ≤ pilot.η z → z ≤ (8+D)*K l*M l →
      let σ := pilot.η z
      let row := fun y => f y * powerIn pilotWave (σ-y)
      Integrable row ∧
      HasDerivAt start (-(pilot.turn σ/(start z)^2) * ∫ y, row y) z ∧
      HasDerivAt pilot.t (start z) σ ∧
      HasDerivAt (fun τ => (start (pilot.t τ))^2)
        (-2 * pilot.turn σ * ∫ y, row y) σ
  law : ∀ U ≤ last l-8*K l,
    h.m (M l*U) = (1-β U)*start (M l*U) + β U*msharp A (fun t => cut |t|) U
  endSwitch : ℝ → ℝ
  endStep : step endSwitch (last l-8*K l) (last l-7*K l)
  endRate : ∀ U ∈ Set.Icc (last l-8*K l) (last l+2),
    HasDerivAt h.m ((1-endSwitch U)/M l*deriv (msharp A (fun t => cut |t|)) U -
      endSwitch U*statRate d/(h.m (M l*U))^2) (M l*U)
  expose : ℝ → ℝ
  margins : PressureRegion.Margins l d
  support : tsupport (margins.gate expose h.m) ⊆ PressureRegion.postRest l d h.m
  gate : step expose ((8+D)*K l) (2*(8+D)*K l)

variable {F : Barrier}
structure Labelled (E : Aperture.Family F) (l : Tag) where
  h : Trial (E.static (total l)) l
  A : Currents h
  law : Feedback A

variable {E : Aperture.Family F}
def released (b : Labelled E l) (U v : ℝ) := Real.sin (releaseAngle b.A b.law.p U v)
def stored (b : Labelled E l) (U a t : ℝ) :=
  (∫ v in a..t, (1-released b U v^2)*jN b.A v)/M l
def hold (b : Labelled E l) (w : ℝ) :=
  stored b (age l w) 0 (age l w)
def radiated (b : Labelled E l) (w : ℝ) := jN b.A (age l w)/(M l)^2
def valid (s : Schedule) (l : Tag) :=
  s.floor ≤ l.1 ∧ total l ∈ Aperture.massRange l.1 ∧
    l.2.2.1 ∈ Set.Icc (0:ℝ) (1/8)

def Labelled.history (b : Labelled E l) :=
  let h := b.h
  let A := b.A
  let f := b.law
  ((h.m,h.η,h.t,h.start,h.turn,h.patch,h.u,h.mark,h.speed,h.B,h.density,h.trace.V),
    (A.Ψ,A.N,A.angle,A.θ,A.excess,A.ports,A.pressure),
    (f.D,f.p,f.cut,f.β,f.start,f.f,f.endSwitch,f.expose,f.margins.ending,f.margins.radial))

def Feedback.settings {A : Currents h} (L : Feedback A) :=
  (L.D,L.p,L.cut,L.β,L.f,L.endSwitch)

/-- One response to every admissible input history, with the same design,
initial density, and gates fixed before the delayed law is imposed. -/
structure TrialResponses (S : Static d) (l : Tag) (a early : ℝ) (B : ℕ → ℝ) (c₀ : ℝ)
    (W : TrialFamily.RateWindow) where
  trial : TrialFamily.History l B W → Trial S l
  current : ∀ h, Currents (trial h)
  input : ∀ h, h.sameClock (trial h).m (trial h).η (trial h).t ∧ (trial h).start = a
  fixed : ∀ h g, (trial h).turn = (trial g).turn ∧
    (trial h).density = (trial g).density ∧ (current h).θ = (current g).θ ∧
    (current h).ports = (current g).ports
  smooth : TrialFamily.SmoothWave (d := d) a (fun h i k => (current h).Ψ i k ∘ (trial h).u)
  estimates : ∀ h, trialEstimates (current h) early c₀ W.jets
  reserve : W.travel ≤ B 0 ∧ ∀ h : TrialFamily.History l B W, ∀ q ∈ TrialFamily.source d a h.finish,
    h.η ((trial h).u q).1 ≤ q.1 + W.travel
  causal : ∀ h g : TrialFamily.History l B W, ∀ σ τ, h.samePast g τ → σ + W.travel ≤ τ →
    σ ≤ min h.finish g.finish →
    ∀ i ∈ d.list, ∀ k > (0:ℝ), Set.EqOn ((current h).Ψ i k ∘ (trial h).u)
      ((current g).Ψ i k ∘ (trial g).u) (TrialFamily.source d a σ)
  uniqueWave : ∀ h Ψ, waveEquation (trial h) Ψ →
    ∀ i ∈ d.list, ∀ k > (0:ℝ), Set.EqOn (Ψ i k ∘ (trial h).u)
      ((current h).Ψ i k ∘ (trial h).u) (TrialFamily.source d a h.finish)

/-- Closure and uniqueness use the original trial family with its fixed
release settings, on the history interval before optical placement. -/
structure ClosedTrials (L : Labelled E l) (early : ℝ) (B : ℕ → ℝ) (c₀ : ℝ) where
  rate : TrialFamily.RateWindow
  family : TrialResponses (E.static (total l)) l L.h.start early B c₀ rate
  chosen : TrialFamily.History l B rate
  trial : family.trial chosen = L.h
  current : HEq (family.current chosen) L.A
  pilot : TrialFamily.History l B rate
  chosenJets : chosen.fullJets
  pilotJets : pilot.fullJets
  pilotEstimates : regularResponse L.law.pilotWave early B c₀
  ownTrial : family.trial pilot = L.law.pilot
  ownWave : HEq (family.current pilot) L.law.pilotWave
  delayed : ∀ h g : TrialFamily.History l B rate, ∀ U ∈ Set.Icc (8*K l) (last l-8*K l),
    Set.EqOn h.m g.m (Set.Iic (M l*(U-3*K l/4))) →
      msharp (family.current h) (fun t => L.law.cut |t|) U =
      msharp (family.current g) (fun t => L.law.cut |t|) U
  unique : ∀ h (feedback : Feedback (family.current h)), feedback.settings = L.law.settings →
    Set.EqOn h.m chosen.m (Set.Icc (L.h.t L.h.start) (M l*(last l+2)))

structure Responses (E : Aperture.Family F) (s : Schedule) where
  value : ∀ l, valid s l → Labelled E l
  measuredPorts : ∀ i, Measurable (fun p : Tag × ℝ =>
    if h : valid s p.1 then (value p.1 h).A.ports i p.2 else 1)
  bound : ℕ → ℕ → ℝ
  exponent : ℕ → ℝ
  inner : ℝ
  common : ℝ
  interior : 0 < inner ∧ inner < common ∧ common < 2
  uniform : ∃ C, ∀ j ≥ s.floor, ∀ c ∈ Aperture.massRange j,
      PressureRegion.staticBounds (E.static c) inner C
  enlarged : ∀ l v, (value l v).law.margins.full ≤ inner
  moving : ∀ orders, ∀ ε > (0:ℝ), ∀ᶠ j in atTop, ∀ (l : Tag) v, l.1 = j →
    let L := value l v
    ∀ p ∈ tsupport (L.law.margins.gate L.law.expose L.h.m),
      inner ≤ pos L.h.m p →
        PressureRegion.movingBounds (E.static (total l)) L.h.m L.A.pressure orders p (r j ^ (-2+ε))
  geometry : Measure Tag → ℝ → ℝ → ℝ → (ℝ → ℝ) →
    Radial × (ℝ → ℝ) × (ℝ → ℝ) × Radial × (ℝ → ℝ)
  opening : ℝ → ℝ
  profile : step opening 1 2
  delay : ℕ → ℝ
  slowDelay : ∀ ε > (0:ℝ), ∀ᶠ j in atTop, delay j ≤ r j ^ ε
  window : ∀ l v, let F := (value l v).law
    F.D = delay l.1 ∧ 2*(8+F.D)*K l < last l-16*K l ∧
    ∀ u, F.expose u = opening (u / ((8+F.D)*K l))
  label : PressureRegion.LabelGate
  early : ℕ → ℝ
  extendsBack : Tendsto early atTop atBot
  buffer : ∀ l v, (value l v).h.start < early l.1 ∧ early l.1 < -3
  estimates : ∀ j, 0 < exponent j ∧ ∀ (l : Tag) v, l.1 = j →
    regularResponse (value l v).A (early j) (bound j) (exponent j)
  rest : ℕ → ℝ
  same : ∀ (l k : Tag) hv hw, TrialFamily.key l = TrialFamily.key k →
    (value l hv).history = (value k hw).history
  memory : ∀ l v, (value l v).h.start < -3
  initial : ∀ l v, Incoming.prehistory (E.static (total l)) l (value l v).h.start (rest l.1)
  incoming : ∀ l v, let h := (value l v).h
    Incoming.Bounds l h.m h.η h.t h.mark h.start (bound l.1)
  trials : ∀ l v, ClosedTrials (value l v) (early l.1) (bound l.1) (exponent l.1)
  plan : ℕ → TrialFamily.JetPlan
  trialPlan : ∀ l v, (trials l v).rate.jets = plan l.1
  exhaust : Tendsto (fun j => (plan j).output) atTop atTop
  slowTrial : ∀ n, subpower atTop r (fun j => (plan j).cost n) 0
  slow : ∀ n, subpower atTop r (fun j => bound j n) 0

/-- The same response multipliers act on all three current coordinates
and on arbitrary L² sections of the actual labels and frequency. -/
def Responses.portField {s : Schedule} {E} (B : Responses (F := F) E s) (i : Multiplet) :
    PortFamily.IsometryField (Tag × ℝ) PortFamily.portSpace PortFamily.portSpace :=
  PortFamily.matrixField
    (fun p => if h : valid s p.1 then (B.value p.1 h).A.ports i p.2 else 1)
    (fun p => by
      split
      · next h => exact ((B.value p.1 h).A.loss i p.2).1
      · simp)
    (B.measuredPorts i)

end BH

end Response

section Exposures
open QG.ScalarModel.Null
namespace BH
open QG.ScalarModel.BH
variable {c : Constants} {x : Realized c} {w : Field x}
variable {J : ℝ} {a : Pair J} {F : Barrier} {f : Factors x}

variable {d : HighClock x f J} {E : Aperture.Family F} {s : Schedule}
variable (b : Responses E s)
def average (μ : Measure Tag) (read : ∀ l, Labelled E l → ℝ) :=
  expect μ fun l => if v : valid s l then read l (b.value l v) else 0
def S_hold (μ : Measure Tag) (w : ℝ) := average b μ (fun _ B => hold B w)
def P_rel (μ : Measure Tag) (w : ℝ) := average b μ (fun _ B => radiated B w)
def S_terminal (μ : Measure Tag) (t w₁ w₂ : ℝ) :=
  average b μ (fun l B => stored B (age l t) (age l w₁) (age l w₂))
def onLabel (read : ∀ l, Labelled E l → Plane → ℝ) (l : Tag) (p : Plane) :=
  if ScalarModel.BH.selected l then
    if v : valid s l then b.label.atTag l * read l (b.value l v) p else 0
  else 0

def incidentAt (l : Tag) (B : Labelled E l) (p : Plane) :=
  let z := p.1-shift l
  B.law.margins.timeGate B.law.expose z * powerIn B.A (B.h.η z)/(B.h.m z)^2

def P_in (μ : Measure Tag) (w : ℝ) :=
  ∫ l, onLabel b incidentAt l (w,1) ∂μ

def stressAt (entry : Entry) (l : Tag) (B : Labelled E l) (p : Plane) : ℝ :=
    let u := (p.1-shift l,p.2)
    let T := B.A.pressure u
    let g := background (E.static (total l)) B.h.m
    B.law.margins.gate B.law.expose B.h.m u *
      match entry with
      | .density => T.1 0 0
      | .flux => T.1 1 0
      | .radial => (g u*T.1) 1 1
      | .angular => T.2

def stressRead (μ : Measure Tag) (entry : Entry) (p : Plane) :=
  ∫ l, onLabel b (stressAt entry) l p ∂μ

def workAt (j : Idx) (l : Tag) (B : Labelled E l) (p : Plane) :=
  let u := (p.1-shift l,p.2)
  let χ := fun w => B.law.margins.gate B.law.expose B.h.m (w-shift l,p.2)
  4*Real.pi*p.2^2 * deriv χ p.1 * fieldN (E.static (total l)) B.h.m u * (B.A.pressure u).1 0 j

def workRead (μ : Measure Tag) (j : Idx) (p : Plane) :=
  ∫ l, onLabel b (workAt j) l p ∂μ

def pricedJets (μ : Measure Tag) (core : Set Tag) (n : ℕ) (ε : ℝ) :=
  let test := fun f => PressureRegion.jetEstimate μ core (onLabel b f) n ε
  let area := fun a : ℝ => 1+a^2
  test incidentAt 1 false ∧
  test (stressAt .density) area true ∧ test (stressAt .flux) area false ∧
  test (stressAt .radial) (fun a => 1+a) true ∧ test (stressAt .angular) area false ∧
  test (workAt 0) 1 true ∧ test (workAt 1) 1 false ∧
  PressureRegion.radialJets n (fun p => 4*Real.pi*p.2^2*stressRead b μ .density p) ∧
  PressureRegion.radialJets n (fun p => p.2*stressRead b μ .radial p) ∧
  PressureRegion.radialJets n (workRead b μ 0)

def massAt (μ : Measure Tag) (ret : ℝ → ℝ) (p : Plane) :=
  ret p.1 + ∫ a in Set.Ioi p.2, 4*Real.pi*a^2*stressRead b μ .density (p.1,a)

def pressureF (μ : Measure Tag) (ret : ℝ → ℝ) (p : Plane) :=
  1-2*massAt b μ ret p/p.2

def lapseEq (μ : Measure Tag) (N F B : Radial) (p : Plane) :=
  let t := stressRead b μ
  let a := 4*Real.pi*p.2
  dr N p = a*N p*(t .radial p - (1-B p^2)*t .density p/F p) +
    a*B p*(1-B p^2)*t .flux p/(F p)^2 - dv B p/F p

def correctionFlux (μ : Measure Tag) (N F B : Radial) (p : Plane) :=
  let L := fun y => lengthFactor N F B p.2 y p.1
  ((P_in b μ p.1 - P_rel b μ p.1)*limUnder atTop L +
    ∫ y in Set.Ioi p.2, workRead b μ 0 (p.1,y)*L y) / N p

def Ubase (μ : Measure Tag) (N F B : Radial) (p : Plane) :=
  let u := correctionFlux b μ N F B p/(4*Real.pi*p.2^2)
  covariantBase (baseMetric N F B p) 0 u (-B p*(1-B p^2)*u/(N p*F p^2))

def workAngularFlux (μ : Measure Tag) (N F B : Radial) (p : Plane) :=
  N p*p.2^2*((baseMetric N F B p)⁻¹*Ubase b μ N F B p) 0 1

def workAngular (μ : Measure Tag) (N F B : Radial) (p : Plane) :=
  let g := baseMetric N F B
  let U := Ubase b μ N F B
  let slope := dv (workAngularFlux b μ N F B) p
  (slope/N p - p.2^2*contraction (fderiv ℝ g p (0,1)) ((g p)⁻¹*U p*(g p)⁻¹)/2 +
    workRead b μ 1 p/(4*Real.pi*N p))/(2*p.2)

def Tgravity (μ : Measure Tag) (N F B : Radial) (p : Plane) : Stress :=
  let t := stressRead b μ
  (covariantBase (baseMetric N F B p) (t .density p) (t .flux p) (t .radial p) +
    Ubase b μ N F B p, t .angular p + workAngular b μ N F B p)

/-- The actual old branch has classical jets on every measured ray,
including its own extension at either time endpoint. -/
structure ReadingRegular (b : Responses E s) (μ : Measure Tag) (R a₀ da collar : ℝ)
    (N B : Radial) (ret A : ℝ → ℝ) : Prop where
  ray : ∀ w ∈ Set.Icc a₀ (120*R^3), ∀ a ≥ collar*ret w,
    let F := pressureF b μ ret
    LapseDomain.Fields N F B (w,a) ∧
      LapseDomain.Transfer N F B (workRead b μ 0) (workAngularFlux b μ N F B) (w,a)
  retarded : ∀ w ∈ Set.Icc a₀ (120*R^3), DifferentiableAt ℝ ret w
  fixedSphere : ∀ w ∈ Set.Icc a₀ (120*R^3),
    DifferentiableAt ℝ (fun t => massAt b μ ret (t,da*R)) w
  horizon : ∀ w ∈ Set.Icc a₀ (120*R^3), DifferentiableAt ℝ A w

structure Reading (b : Responses E s) (μ : Measure Tag) (R a₀ da : ℝ)
    (hard : ℝ → ℝ) where
  N : Radial
  β : ℝ → ℝ
  shift : step (fun u => (1-β u)/2) 3 5
  ret : ℝ → ℝ
  balance : ∀ w, ret w = hard w-S_hold b μ w
  B : Radial
  common : ∀ p, B p = β (p.2/ret p.1)
  collar : ℝ
  shared : collar = b.common
  extendsThrough : 0 < collar ∧ collar < 2
  A : ℝ → ℝ
  fixed : (N,β,ret,B,A) = b.geometry μ R a₀ da hard
  constraints : ∀ w ∈ Set.Icc a₀ (120*R^3), 0 < ret w ∧
    let F := pressureF b μ ret
    Tendsto (fun a => N (w,a)) atTop (𝓝 1) ∧
    (∀ a ≥ collar*ret w, 0 < N (w,a) ∧ lapseEq b μ N F B (w,a)) ∧
    collar*ret w < A w ∧ F (w,A w) = 0 ∧ 0 < dr F (w,A w) ∧
    (∀ a > A w, 0 < F (w,a)) ∧ 8 < da
  regular : ReadingRegular b μ R a₀ da collar N B ret A

variable {b} {μ : Measure Tag} {R a₀ da : ℝ} {hard : ℝ → ℝ}
variable (U : Reading b μ R a₀ da hard)
theorem Reading.unique (V : Reading b μ R a₀ da hard) : U = V := by
  have same := U.fixed.trans V.fixed.symm
  have collar := U.shared.trans V.shared.symm
  cases U
  cases V
  simp only [Prod.mk.injEq] at same
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := same
  cases collar
  rfl

def Reading.g := baseMetric U.N (pressureF b μ U.ret) U.B
def Reading.T := Tgravity b μ U.N (pressureF b μ U.ret) U.B

def readMass (w : ℝ) : Place → ℝ
  | .far => U.ret w
  | .fixed => massAt b μ U.ret (w,da*R)
  | .horizon => U.A w/2

theorem Reading.regularAt {w a : ℝ} (hw : w ∈ Set.Icc a₀ (120*R^3))
    (ha : U.collar*U.ret w ≤ a) :
    LapseDomain.Fields U.N (pressureF b μ U.ret) U.B (w,a) ∧
      LapseDomain.Transfer U.N (pressureF b μ U.ret) U.B (workRead b μ 0)
        (workAngularFlux b μ U.N (pressureF b μ U.ret) U.B) (w,a) :=
  U.regular.ray w hw a ha

theorem Reading.radialMassDerivative {w a : ℝ} (hw : w ∈ Set.Icc a₀ (120*R^3))
    (ha : U.collar*U.ret w ≤ a) :
    HasDerivAt (fun r => massAt b μ U.ret (w,r)) (dr (massAt b μ U.ret) (w,a)) a := by
  apply LapseDomain.hasRadialDerivative (Q := massAt b μ U.ret) (p := (w,a))
  have hp : 0 < a := (mul_pos U.extendsThrough.1 (U.constraints w hw).1).trans_le ha
  have hF := (U.regularAt hw ha).1.sign
  have hG : DifferentiableAt ℝ (fun p : Plane => 1-pressureF b μ U.ret p) (w,a) :=
    (differentiableAt_const (1:ℝ)).sub hF
  have hr : DifferentiableAt ℝ (Prod.snd : Plane → ℝ) (w,a) := differentiableAt_snd
  have hM := (hr.mul hG).mul_const (2:ℝ)⁻¹
  apply hM.congr_of_eventuallyEq
  have hs : ContinuousAt (Prod.snd : Plane → ℝ) (w,a) := continuous_snd.continuousAt
  filter_upwards [hs.eventually_ne hp.ne'] with p hp'
  change massAt b μ U.ret p = p.2*(1-pressureF b μ U.ret p)*(2:ℝ)⁻¹
  simp only [pressureF]
  field_simp [hp']
  ring

theorem Reading.massDerivative {w : ℝ} (hw : w ∈ Set.Icc a₀ (120*R^3)) (j : Place) :
    HasDerivAt (fun t => readMass U t j) (deriv (fun t => readMass U t j) w) w := by
  apply DifferentiableAt.hasDerivAt
  cases j
  · exact U.regular.retarded w hw
  · exact U.regular.fixedSphere w hw
  · exact (U.regular.horizon w hw).div_const 2

def localPower (p : Plane) :=
  -4*Real.pi*p.2^2*stressRead b μ .flux p - correctionFlux b μ U.N (pressureF b μ U.ret) U.B p
def readPower (w : ℝ) : Place → ℝ
  | .far => P_rel b μ w
  | .fixed => localPower U (w,da*R)
  | .horizon => localPower U (w,U.A w)/(1-2*dr (massAt b μ U.ret) (w,U.A w))

def timelike (w : ℝ) :=
  let p := (w,U.A w)
  deriv U.A w < 0 ∧ (U.T p).1 0 0 < 0 ∧
    sqLength (U.g p) (1,deriv U.A w) < 0 ∧
    ∀ᶠ a in 𝓝[<] (U.A w), pressureF b μ U.ret (w,a) < 0 ∧ U.B (w,a) = 1

def massTests (a : Pair J) (F : Barrier) (i : Bool) (ε : ℝ) :=
  let I := Set.Icc a₀ (120*R^3)
  (∀ t ∈ I, let y := t/R^3
            (∀ j, |readMass U t j/R - muLaw a F i y| ≤ ε) ∧
            |(U.ret t/R)^3 - ((mf a i)^3-3*alpha F*y)| ≤ ε ∧
            (∀ a ≥ U.collar*U.ret t,
              let p := (t,a)
              4*Real.pi*a^2*‖einstein U.g Prod.snd p-U.T p‖ ≤ R^(-3+ε)) ∧
            (R^(7/4:ℝ) ≤ t → timelike U t)) ∧
  (∀ j, let f := fun w => |deriv (fun v => readMass U v j) w+readPower U w j|
        IntegrableOn f I ∧ (∫ w in I, f w) ≤ ε/R) ∧
  ∀ y ∈ windows, ∀ j, let w := y*R^3
                      |R*(readMass U w j-readMass U (w+R) j)-alpha F/muLaw a F i y^2| ≤ ε

end BH

end Exposures

section LightClock
open QG.ScalarModel.Null
namespace BH
open QG.ScalarModel.BH
variable {c : Constants} {x : Realized c} {w : Field x}
variable {J : ℝ} {a : Pair J} {F : Barrier} {f : Factors x}

variable {E : Aperture.Family F}

variable {d : HighClock x f J} (Y : Analysis w a d) (b : Aperture.Travel E d.s)
def lengthRead (i : Bool) (R w ρ : ℝ) :=
  let m := Mstar Y i R
  m*Aperture.opticalShift b (Y.center i R) (Zstar Y i R) ((w-origin Y i R)/m) (ρ/m)

def endpoints (i : Bool) (R t w y : ℝ) :=
  let u := max w (R^(5/4:ℝ))
  let lo := R^(3/2:ℝ)/64
  let f := fun a => a + lengthRead Y b i R u a
  y ∈ Set.Icc lo t ∧ (if t-u ≤ f lo then y = lo else f y = t-u)

structure NullDates (Y : Analysis w a d) (b : Aperture.Travel E d.s) (i : Bool) (R : ℝ) where
  geometry : OpticalGeometry.Geometry
  source : Plane → OpticalGeometry.Rows
  inner : ℝ
  bound : ℝ
  τ : ℝ → ℝ → ℝ
  endpoint : ℝ → ℝ → ℝ

def RayTest {Y : Analysis w a d} {b : Aperture.Travel E d.s} {i : Bool} {R : ℝ}
    (D : NullDates Y b i R) (ret : ℝ → ℝ) (w ε : ℝ) :=
  (∀ ρ ∈ rayRegion R, |D.τ w ρ - (w+ρ+lengthRead Y b i R w ρ)| ≤ R^(7/8+ε)) ∧
  OpticalGeometry.AreaTest D.geometry R ε (ret w) (D.τ w)

end BH

end LightClock

section Cover
open scoped Classical Matrix.Norms.Frobenius
open QG.ScalarModel.Null
namespace BH
open QG.ScalarModel.BH
variable {c : Constants} {x : Realized c} {w : Field x}
variable {J : ℝ} {a : Pair J} {F : Barrier} {f : Factors x}

variable {R : ℝ} (H : Harmonics) (B : Cover R)

def fluxLoss (a : Pair J) (F : Barrier) (i : Bool) (u v : ℝ) :=
  ∑' j, ∫ y in u..v, ∫ k in Set.Ioi (0:ℝ), k*occupation F j (muLaw a F i y*k)/(2*Real.pi)

def fractional (a : Pair J) (F : Barrier) (w : Field x) (i : Bool) (u v ε : ℝ) :=
  let t := 100*R^3
  let A := nominal R t (u*R^3)
  let D := nominal R t (v*R^3)
  let f := fluxLoss a F i u v
  f = muLaw a F i u - muLaw a F i v ∧ ∀ o, ∃ y,
    raw H B w o t A D (pulse a w i R) y ∧ ‖R⁻¹ • y - f • pulse a w i R‖ ≤ ε

variable {s : Schedule} {E : Aperture.Family F} {μ : Measure Tag} {b : Responses E s}
variable {t₀ d : ℝ} {V : ℝ → ℝ}
def precise (w : Field x) (P : Charges x) (U : Reading b μ R t₀ d V)
    (v : x.H.E) (w₁ w₂ y₁ y₂ ε : ℝ) (measured : Bool) :=
  let t := 100*R^3
  let S := S_terminal b μ t w₁ w₂
  let err := if measured then R^(-9/8+ε) else R^(-3/2+ε)
  let L := fun j t => U.ret t-readMass U t j
  |S| ≤ R^(-1/2+ε) ∧ ∀ o, ∃ y z,
    raw H B w o t (y₁/R) (y₂/R) v y ∧ raw H B w o t (y₁/R) (y₂/R) x.o z ∧
    (¬measured → increments P v y R w₁ w₂ ε) ∧
    ∀ j, |readMass U w₁ j-readMass U w₂ j -
      ((⟪v,y⟫_ℂ-⟪x.o,z⟫_ℂ).re + S + (L j w₂-L j w₁))| ≤ err

variable {k : HighClock x f J} {Y : Analysis w a k} {travel : Aperture.Travel E k.s}
def endpointTests (P : Charges x) (i : Bool) (ε gap : ℝ) (D : NullDates Y travel i R)
    (U : Reading b μ R t₀ d V) :=
  let t := 100*R^3
  let v := pulse a w i R
  (∀ w₁ ∈ Set.Icc t₀ t, ∀ w₂ ∈ Set.Icc w₁ t, ∃ y₁ y₂,
    endpoints Y travel i R t w₁ y₁ ∧ endpoints Y travel i R t w₂ y₂ ∧ y₂ ≤ y₁ ∧
    precise H B w P U v w₁ w₂ y₁ y₂ ε false) ∧
  let marks := interiorTimes R (120*R^3) gap
  let reads := interiorTimes R t gap
  OpticalGeometry.Constrained f v R gap D.inner D.bound D.geometry D.source ∧
  OpticalGeometry.Rays D.geometry R gap ((Y.center i R)^(5/2:ℝ)) marks D.τ ∧
  OpticalGeometry.Hits R reads D.τ t (D.endpoint t) ∧
  (∀ w ∈ marks, RayTest D U.ret w ε) ∧
  ∀ w₁ ∈ reads, ∀ w₂ ∈ reads, w₁ ≤ w₂ →
    precise H B w P U v w₁ w₂ (D.endpoint t w₁) (D.endpoint t w₂) ε true

end BH

end Cover

section Outgoing
open QG.ScalarModel.Null
namespace BH
open QG.ScalarModel.BH
variable {c : Constants} {x : Realized c} {w : Field x}
variable {J : ℝ} {a : Pair J} {F : Barrier} {f : Factors x}

variable {n m : ℕ}

def carry (a : Pair J) (w : Field x) (i : Bool) (V : Iso (Dits m) x.H)
    (R t : ℝ) : Iso (Dits m) x.H :=
  ((((x.F.scaling (length c R)).trans x.J).trans (load (a.ref i) w R 8)).trans
    (elapsed x t)).toLinearIsometry.comp V

def outgoingLaw (a : Pair J) (F : Barrier) (i : Bool) (d : Sample n) :=
  spectrumAt d (fun j y k => occupation F j (muLaw a F i y*k))

variable {d : HighClock x f J} {E : Aperture.Family F}
def Outgoing (H : Harmonics) (Y : Analysis w a d) (b : Aperture.Travel E d.s) (i : Bool) :=
  ∀ m (V : ℝ → Iso (Dits m) x.H), occupied x V →
    (∀ T ∈ Set.Ioc (0:ℝ) 120, ∀ n (D : ℝ → Sample n), regularSamples D T →
      ∀ k, ∀ ε > (0:ℝ), ∀ᶠ R in atTop, ∀ optical : Bool, ∃ p g,
        (∀ y ∈ Set.range (D R).y, if optical then endpoints Y b i R (T*R^3) (y*R^3) (p y*R)
          else p y = R^2*(T-y)) ∧ ortho (waveAxes H c (D R) R p) g ε ∧
        thermalTest w g (outgoingLaw a F i (D R)) (carry a w i (V R) R (T*R^3)) k ε) ∧
    ∀ D : ℝ → Sample 2, regularSamples D 100 → (∀ᶠ R in atTop, twin (D R)) →
      ∀ k, ∀ ε > (0:ℝ), ∀ᶠ R in atTop, ∃ g,
        ortho (waveAxes H c (D R) R (fun y => R^2*(100-y))) g ε ∧
        clicks w g (outgoingLaw a F i (D R)) (carry a w i (V R) R (100*R^3)) k ε

end BH

end Outgoing

section AngularSamples
open scoped Matrix.Norms.Frobenius
open QG.ScalarModel.Null
namespace BH
open QG.ScalarModel.BH
variable {c : Constants} {x : Realized c} {J : ℝ} {s : Schedule}

namespace Angular
open QG.ScalarModel.BH.Angular
variable {n m : ℕ} {I : Finset ModeIndex}

variable {a : Pair J} {w : Field x} {F : Barrier} {f : Factors x}
variable {d : HighClock x f J} {E : Aperture.Family F}

def normalEntry (a : Pair J) (F : Barrier) (b : Bool) (D : ListAt I n) : MatrixN n :=
  fun i l => if D.y i = D.y l then
    ∑ j ∈ I, ∫ k in Set.Ioi (0:ℝ),
      cis (-k*(D.offset l-D.offset i)) * D.form i j k * conj (D.form l j k) *
        occupation F j (muLaw a F b (D.y i)*k)
    else 0

def packets (H : Harmonics) (Y : Analysis w a d) (b : Aperture.Travel E d.s) (i : Bool) :=
  ∀ m (V : ℝ → Iso (Dits m) x.H), occupied x V → ∀ I : Finset ModeIndex,
    (∀ T ∈ Set.Ioc (0:ℝ) 120, ∀ n (D : ℝ → ListAt I n), regular D T →
      ∀ k, ∀ ε > (0:ℝ), ∀ᶠ R in atTop, ∀ optical : Bool, ∃ p g,
        (∀ y ∈ Set.range (D R).y, if optical then endpoints Y b i R (T*R^3) (y*R^3) (p y*R)
          else p y = R^2*(T-y)) ∧ ortho (axes H c (D R) R p) g ε ∧
        thermalTest w g (normalEntry a F i (D R)) (carry a w i (V R) R (T*R^3)) k ε) ∧
    ∀ D : ℝ → ListAt I 2, regular D 100 → (∀ᶠ R in atTop, quadrupole (D R)) →
      ∀ k, ∀ ε > (0:ℝ), ∀ᶠ R in atTop, ∃ g,
        ortho (axes H c (D R) R (fun y => R^2*(100-y))) g ε ∧
        clicks w g (normalEntry a F i (D R)) (carry a w i (V R) R (100*R^3)) k ε

end Angular

end BH

end AngularSamples

section MassLoss
open QG.ScalarModel.Null
namespace BH
open QG.ScalarModel.BH
variable {c : Constants} {x : Realized c} {w : Field x}
variable {J : ℝ} {a : Pair J} {F : Barrier} {f : Factors x}

variable {k : HighClock x f J} {E : Aperture.Family F}
def inverseAccess (Y : Analysis w a k) (i : Bool) :=
  let read := activation k.s
  ∃ (K H : Hilbert) (J : Split x.H K H) (z : K.E) (P : Spectral H Tag)
    (flag : Op H) (U : ℝ → ℝ → Unitary H H),
    ‖z‖ = 1 ∧ IsSelfAdjoint flag ∧ flag*flag = flag ∧
    (∀ D, MeasurableSet D → Commute flag (P.P D)) ∧
    (∀ R v, U R 0 v = v ∧ Continuous (fun t => U R t v)) ∧
    (∀ᶠ R in atTop, ∀ v, Y.μ (read R) v = P.law (flag (U R 1 (J.pair v z)))) ∧
    ∃ C > (0:ℝ), ∀ᶠ R in atTop, ∀ t ∈ Set.Icc (0:ℝ) 1,
      let v := actual a w i R (read R)
      ∃ σ : State x.H, (∀ A, σ.read A = ev (U R t (J.pair v z)) (J.left.pull A)) ∧
        MeanBound σ x.D.energy (C*R*c.mass)

structure System (w : Field x) (f : Factors x) (J : ℝ) (F : Barrier) where
  pair : Pair J
  H : Harmonics
  widthFamily : Nonempty (ClockMargins.WidthFamily pair)
  prices : Charges x
  clock : HighClock x f J
  clockEntry : ClockEntry.Contract clock
  Y : Analysis w pair clock
  orbit : ℝ → Amp → ℝ → Amp
  sameOrbit : ∀ i, ∀ᶠ R in atTop, ∀ t ∈ Set.Icc 0 (2 * activation clock.s R / R),
    orbit R (launchData (pair.ref i) 8) t =ᵐ[volume] Y.path.z i R t
  allFits : ∀ D, CompactShapes D → ∃ A : Atlas D J,
    RegularTestsAt w F H A ⟨f, clock, Y.path.symbols, orbit⟩
  prior : ∃ (D : Set ScalarModel.BH.Shape) (A : Atlas D J), CompactShapes D ∧
    RegularTestsAt w F H A ⟨f, clock, Y.path.symbols, orbit⟩ ∧
    ∃ h : pair.width ∈ Set.Ioo 0 A.d, ∃ C : pair.C = A.C,
    ∀ i, ∃ hP : pair.P i ∈ D, C ▸ pair.ref i = A.ref pair.width h (pair.P i) hP
  selected : Concentration Y
  receiver : ∀ i, inverseAccess Y i
  designs : Aperture.Family F
  reference : ∀ c > (0:ℝ), PointSplit.StaticPressures (designs.static c)
  aperture : designs.Margins clock.s
  wave : Responses designs clock.s
  core : Bool → ℝ → Set Tag
  margin : ∀ i, rapid atTop id (fun R => 1 - (weights Y i R).real (core i R)) ∧
    ∀ᶠ R in atTop, MeasurableSet (core i R) ∧
      ∀ l ∈ core i R, ScalarModel.BH.selected l ∧ valid clock.s l
  agePlateau : ∀ i, ∀ᶠ R in atTop, ∀ l ∈ core i R,
    ∀ w ≤ 120*R^3+1, age l w ≤ 133*(M l)^2
  labelPlateau : ∀ i, ∀ᶠ R in atTop, ∀ l ∈ core i R, total l / r l.1 ∈ Set.Icc 0.48 2.05
  tails : ∀ i n, ∀ q > (0:ℝ), ∀ᶠ R in atTop,
    pricedJets wave (weights Y i R) (core i R) n (R^(-q))
  travel : Aperture.Travel designs clock.s
  timing : ∀ l, valid clock.s l → ∃ y : Aperture.Optics travel l, Aperture.lossless y

variable (B : BH.System w f J F)
def System.fitModel : FitModel x J := ⟨f, B.clock, B.Y.path.symbols, B.orbit⟩
def startTime := activation B.clock.s
def input (i : Bool) (R : ℝ) := pulse B.pair w i R
def means (i : Bool) (R : ℝ) := hardMean x B.prices (input B i R)
def labels (i : Bool) (R : ℝ) := weights B.Y i R
abbrev GeometryRead (i : Bool) (R : ℝ) :=
  Reading B.wave (labels B i R) R (startTime B R) B.pair.d (means B i R)

def transit (i : Bool) (R ε q : ℝ) (U : GeometryRead B i R) :=
  let μ := labels B i R
  let W := B.wave
  let lastTime := 100*R^3
  let I := Set.Icc (startTime B R) (120*R^3)
  (∀ t ∈ I, let S := S_hold W μ
            |S t| ≤ R^(-1/2+ε) ∧
            |U.ret t - average W μ (fun l b =>
              M l - (∫ v in (0:ℝ)..age l t, jN b.A v)/M l)| ≤ R^(-q) ∧
            (t ≤ R^(5/4:ℝ) → |S t|+|U.ret t - expect μ M| ≤ R^(-q)) ∧
            (R^(7/4:ℝ) ≤ t →
              |P_rel W μ t - average W μ (fun l b => accepted (B.designs.design (total l))
                (ρ b.h (age l t))/(M l)^2)| ≤ R^(-4+ε))) ∧
  (∀ n (t : Fin (n+1) → ℝ), Monotone t → Set.range t ⊆ I →
    (∑ j : Fin n, |S_hold W μ (t j.succ)-S_hold W μ (t j.castSucc)|) ≤ R^(-1/2+ε)) ∧
  ∀ w₁ ∈ I, ∀ w₂ ∈ Set.Icc w₁ (lastTime-16*R^(3/2:ℝ)),
    |S_terminal W μ lastTime w₁ w₂| ≤ R^(-q)

/-- Volume IV · Both quantitative bounds on the aperture deficit and its stationary
comparison. This uses the same two end powers that enter the work tensor. -/
def ApertureGap (i : Bool) :=
  ∃ L > (0:ℝ), ∃ C > (0:ℝ), ∀ ε > (0:ℝ), ∀ᶠ R in atTop,
    ∀ t ∈ Set.Icc (R^(7/4:ℝ)) (120*R^3),
      let μ := labels B i R
      let W := B.wave
      let actual := P_in W μ t - P_rel W μ t
      let frozen := average W μ (fun l b =>
        if ScalarModel.BH.selected l then
          Aperture.missing (B.designs.design (total l)) (ρ b.h (age l t))/(M l)^2
        else 0)
      |actual-frozen| ≤ R^(-4+ε) ∧
      Aperture.GapBounds R (B.designs.errorOn R) ε L C actual

def markedBare (i : Bool) :=
  ∃ lower > (0:ℝ), ∃ upper > lower, ∀ ε > (0:ℝ), ∀ q > (0:ℝ), ∀ᶠ R in atTop, ∀ late,
    let t := BareCut.date late R
    BareCut.AtMark x B.prices R (means B i R t) lower upper ε q (actual B.pair w i R t)

def BareReadings (i : Bool) :=
  (∀ R > 0, conserved (B.pair.ref i) w R 8) ∧
  ∃ κ > (0:ℝ), ∃ C > (0:ℝ), ∃ R₀ > (0:ℝ), ∃ (U : ∀ R > R₀, GeometryRead B i R)
    (A : ∀ R > R₀, Cover R) (D : ∀ R > R₀, NullDates B.Y B.travel i R),
    (∀ R h, (D R h).inner = κ*R^(3/2:ℝ) ∧ (D R h).bound = C) ∧
    (∀ ε > (0:ℝ), ∀ q > (0:ℝ), ∀ gap > (0:ℝ), ∀ᶠ R in atTop, ∀ h,
      (∀ l ∈ B.core i R, ∀ v : valid B.clock.s l,
        let L := B.wave.value l v
        ∀ p ∈ PressureRegion.readingPoints windows R (startTime B R) (B.pair.d*R)
            (fun w => (U R h).collar*(U R h).ret w),
          p.1 - shift l > 0 → L.law.margins.untapered L.h.m (p.1-shift l,p.2)) ∧
      (∀ l ∈ B.core i R, Aperture.Covered B.designs R (A R h) l) ∧
      massTests (U R h) B.pair F i ε ∧ transit B i R ε q (U R h) ∧
      endpointTests B.H (A R h) B.prices i ε gap (D R h) (U R h)) ∧
    (∀ u > (0:ℝ), ∀ v ∈ Set.Ioo u 100, ∀ ε > (0:ℝ), ∀ᶠ R in atTop,
      ∀ h, fractional B.H (A R h) B.pair F w i u v ε) ∧ markedBare B i

theorem BareReadings.marks {i : Bool} (h : BareReadings B i) : markedBare B i := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, marks⟩ := h
  exact marks

end BH

open QG.ScalarModel.BH in
def MassReadings {c : Constants} {x : Realized c} {w : Field x} {f : Factors x} {J : ℝ}
    {F : Barrier} (B : BH.System w f J F) :=
  Hawking w F J ∧ ∀ i, BH.BareReadings B i ∧ BH.Outgoing B.H B.Y B.travel i ∧
    BH.Angular.packets B.H B.Y B.travel i

end MassLoss

end QG.Canonical
