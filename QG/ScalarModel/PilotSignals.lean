import QG.ScalarModel.Stations

/-! Volume III · Sequential phase registers and the statistical test on the occupied
signal. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal ComplexOrder ComplexConjugate
namespace QG.ScalarModel

open scoped Classical
open Null Shares
namespace Stations

variable {c : Constants} {x : Realized c} {w : Field x} {e : Background x} {H : Harmonics}
variable {b : ℝ} {χ : Test} {N : ℕ} {S : History → Tangent} {P : Prior e χ b H}

def gridScale (N : ℕ) := (N:ℝ)^(-1/24:ℝ)
def frequency (N : ℕ) (i : Fin 6) :=
  if i.val < 2 then (N:ℝ)^(25/24:ℝ) else (N:ℝ)^(9/4:ℝ)
def levels (N : ℕ) (i : Fin 6) (K : ℝ) :=
  if i.val < 2 then ⌊(N:ℝ)^4*gridScale N/K⌋₊ else ⌊(N:ℝ)^(7/4:ℝ)⌋₊

def probeShape (h : ℝ → ℝ) : Prop :=
  (∀ n : ℕ, ContDiff ℝ n h) ∧ tsupport h ⊆ Set.Ioo 0 1 ∧ h ≠ 0 ∧
  ∀ j : ℕ, j ≤ 47 → (∫ t, h t*t^j) = 0

def phaseSample (g : ℝ → Amp) (h : ℝ → ℝ) :=
  ∫ p : ℝ × ℝ, if p.2 < p.1 then h p.1 * h p.2 * (pairAmp (g p.1) (g p.2)).im else 0

def slope (g : ℝ → Amp) (K : ℝ) :=
  (2/K)*deriv (fun t => (pairAmp (g 0) (g t)).im) 0

structure Arm (w : Field x) (L : ℝ) where
  start : ℝ
  stop : ℝ
  forward : start < stop
  h : ℝ → ℝ
  axis : ℝ → Amp
  valid : (∀ m : ℕ, ContDiff ℝ m h) ∧ tsupport h ⊆ Set.Icc start stop ∧
    ∀ t, Amplitude (axis t)
  P : ℕ
  sample : ℝ → ℝ
  bump : (∀ m : ℕ, ContDiff ℝ m sample) ∧ tsupport sample ⊆ Set.Ioo 0 1
  weights : Fin P → ℝ
  normalized : (∑ i, weights i ^ 2) = 1 ∧
    ∃ B > (0:ℝ), ∀ i, weights i = B*sample ((i.val:ℝ)/P)
  clip : ℝ → ℝ
  smooth : (∀ n : ℕ, ContDiff ℝ n clip) ∧ (∃ B : ℝ, ∀ r, |clip r| ≤ B) ∧
    ∀ r, |r| ≤ 1 → clip r = r
  H : Fin P → ℝ → Op x.H
  cut : Op x.H
  projection : cut * cut = cut ∧ IsSelfAdjoint cut
  offset : ℝ → ℝ
  force : ∀ j t,
    let c₀ := Real.sqrt P
    let B := (w.Φ (dilate L (axis (t/L)))).bounded (fun v => ↑(c₀ * clip (v/c₀)))
    H j t = offset t • (1 : Op x.H) +
      (-c.hbar/L * Real.sqrt j.val * h (t/L)) • (cut * B * cut) ∧
    ∀ v, 0 ≤ (⟪v,H j t v⟫_ℂ).re
  U : Fin P → ℝ → Unitary x.H x.H
  flight : ∀ j, ∀ t ∈ Set.Icc (L*start) (L*stop), ∀ v,
    let f := fun s => x.wait (L*start-s) (H j s (U j s v))
    IntervalIntegrable f volume (L*start) t ∧
    x.wait (L*start-t) (U j t v) = v + (-Complex.I/c.hbar) • (∫ s in L*start..t, f s)

variable {L : ℝ}

def Arm.branch (a : Arm w L) (r : ℕ) : Op x.H :=
  if r < a.P then
    ∑ j, ((a.weights j / Real.sqrt a.P : ℝ) * cis (-2*Real.pi*r*j.val/a.P)) •
      unitaryOp (a.U j (L*a.stop))
  else 0

abbrev Record := Fin 6 → ℕ
def prefixRecord (r : Record) (i : Fin 6) : Record := fun j => if j < i then r j else 0

def armPair (a : ℝ → ℝ) (d e : ℝ) (h : ℝ → ℝ) :=
  d < e ∧ (∀ n : ℕ, ContDiff ℝ n a) ∧ (∀ y, 0 ≤ a y) ∧
    (∫ y, a y) = 1 ∧ h = fun t => a (t-d) - a (t-e)

def Window (P : Prior e χ b H) (disk : Fin 5) (N : ℕ) (C K : ℝ) (h₀ : ℝ → ℝ)
    (i : Fin 6) (a : Arm w L) :=
  let τ := a.stop-a.start
  a.P = levels N i K ∧ frequency N i / C ≤ K ∧ K ≤ C*frequency N i ∧
    if i.val < 2 then
      a.cut = 1 ∧ gridScale N/(C*K) ≤ τ ∧ τ ≤ C*gridScale N/K ∧
      a.h = (fun t => h₀ ((t-a.start)/τ)/τ) ∧
      ∃ (f : TT) (y : Space3),
        flat (f,0) (f,0) = 1 ∧ SliceSupport (f,0) (Metric.ball y (C/N)) ∧
          ‖y‖ < b ∧ b - ‖y‖ ≤ C/N ∧ ‖y‖⁻¹ • y ∈ (P.disks disk).region ∧
          ∀ t, a.axis t = if i = 0 then Real.sqrt (c.hbar/K) • amplitude c.hbar ((f,0),0)
            else Real.sqrt (c.hbar*K) • amplitude c.hbar (0,f,0)
    else
      1/C ≤ τ ∧ ∃ u d d', armPair u d d' a.h ∧
        tsupport u ⊆ Metric.ball 0 (C/N) ∧ a.start ≤ d ∧ d' ≤ a.stop ∧
        ∃ n : ℕ, (n:ℝ) ≤ C*(N:ℝ)^(3/4:ℝ) ∧ ∃ f g : Fin n → Amp,
          (∀ t, a.axis t ∈ Submodule.span ℝ (Set.range f ∪ Set.range g)) ∧
          ∃ F : OscFrame w (Fin n), (∀ j, F.q j = dilate L (f j) ∧ F.p j = dilate L (g j)) ∧
            ∀ y v, a.cut (F.V y v) = if (∑ j, y j) ≤ C*a.P then F.V y v else 0

structure PilotPlan (w : Field x) (P : Prior e χ b H) (N : ℕ) (L C : ℝ) where
  disk : Fin 5
  h₀ : ℝ → ℝ
  shape : probeShape h₀
  K : Fin 6 → ℝ
  separated : ∀ i j, i < j → 2*K i < K j
  arms : Fin 6 → Record → Arm w L
  adaptive : ∀ i r, arms i r = arms i (prefixRecord r i)
  ready : ℝ
  finish : ℝ
  limits : 0 ≤ ready ∧ finish < P.time ∧
    ∀ i r, ready ≤ (arms i r).start ∧ (arms i r).stop ≤ finish ∧
      Window P disk N C (K i) h₀ i (arms i r)
  schedule : ∀ r i j, i < j → (arms i r).stop ≤ (arms j r).start
  records : Finset Record
  all : ∀ r, r ∈ records ↔ ∀ i, r i < (arms i r).P
  estimate : Record → P.box
  miss : Set Record

variable {C : ℝ} (T : PilotPlan w P N L C)

def PilotPlan.outcome (r : Record) : Op x.H :=
  let u := T.arms
  let last := fun i : Fin 6 => if i.val = 0 then T.ready
    else (u ⟨i.val-1,by omega⟩ r).stop
  unitaryOp (x.wait (L*(T.finish - (u 5 r).stop))) *
    (List.ofFn fun i => (u i r).branch (r i) *
      unitaryOp (x.wait (L*((u i r).start - last i)))).reverse.prod

def PilotPlan.total : Prop :=
  (∑ r ∈ T.records, (T.outcome r).adjoint * T.outcome r) = 1

def PilotPlan.probability (ρ : State x.H) (r : Record) :=
  (ρ.read ((T.outcome r).adjoint * T.outcome r)).re

def geometricError (θ y : P.box) (p : Four) (js : List Index) : ℝ :=
  let g := (P.D θ.val).g
  let g' := (P.D y.val).g
  let a := (P.D θ.val).field
  let a' := (P.D y.val).field
  |jet4 (a-a') js p| + ∑ i, ∑ j, |jet4 (fun z => g z i j - g' z i j) js p|

def PilotPlan.rms (ρ : State x.H) (f : P.box → ℝ) :=
  Real.sqrt (∑ r ∈ T.records, T.probability ρ r * (f (T.estimate r))^2)

def PilotPlan.precision (ρ : State x.H) (θ : P.box) (p : Four) (js : List Index) (r : ℝ) :=
  let R := fun y : P.box => (P.D y.val).affine r
  T.rms ρ (fun y => ‖y.val-θ.val‖) + T.rms ρ (fun y => geometricError θ y p js) +
    T.rms ρ (fun y => |R y-R θ| + |(P.D y.val).rim-(P.D θ.val).rim| +
      4*Real.pi*|(P.D y.val).rim^2-(P.D θ.val).rim^2|)

end Stations
end QG.ScalarModel
