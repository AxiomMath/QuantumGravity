import QG.Canonical.PilotSettings

/-! The selected source lists and endpoint frames are fixed in laboratory coordinates
before the occupied trial. -/

noncomputable section
open Filter MeasureTheory
open scoped Classical InnerProductSpace Matrix.Norms.Frobenius

namespace QG.Canonical.StationSources
open ScalarModel ScalarModel.Null ScalarModel.Stations QG.Canonical.Null StationPlacement

/-- Error in amplitude and in half energy at the comoving scale. -/
def axisError (b L ε : ℝ) (actual ideal : Amp) : Prop :=
  let d := actual - ideal
  let h := weightedAmp d fun p => Real.sqrt (b*L*‖p‖)
  Amplitude d ∧ normAmp d ≤ ε ∧ Amplitude h ∧ normAmp h ≤ ε

def skewMatrix {ι : Type*} (f : ι × Bool → Amp) : Matrix (ι × Bool) (ι × Bool) ℝ :=
  fun i j => 2 * (pairAmp (f i) (f j)).im

def canonicalSkew (ι : Type*) : Matrix (ι × Bool) (ι × Bool) ℝ :=
  fun i j => if i.1 = j.1 then if i.2 = j.2 then 0 else if i.2 then -1 else 1 else 0

/-- Correct one stationary list by a real change of basis near the identity.
The actual oscillator frame supplies the exact number and skew laws. -/
def corrected {ι : Type*} [Fintype ι] (b L ε : ℝ)
    (ideal raw installed : ι × Bool → Amp) : Prop :=
  0 < ε ∧
  (∀ i, Amplitude (ideal i) ∧ Amplitude (raw i) ∧
    axisError b L ε (raw i) (ideal i) ∧ axisError b L ε (installed i) (ideal i)) ∧
  ∃ B : Matrix (ι × Bool) (ι × Bool) ℝ,
    ‖B - 1‖ ≤ ε ∧ B.transpose * skewMatrix raw * B = canonicalSkew ι ∧
    ∀ j, installed j =ᵐ[volume] ∑ i, B i j • raw i

end QG.Canonical.StationSources

namespace QG.Canonical.Stations
open ScalarModel ScalarModel.Stations

variable {c : Constants} {x : Realized c} {w : Field x} {L : ℝ}

/-- One phase register across an arm, with a cut fixed separately on each
powered window. The Schrödinger equation uses the resulting Hamiltonian. -/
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
  generator : ℝ → Op x.H
  H : Fin P → ℝ → Op x.H
  cut : ℝ → Op x.H
  projection : ∀ t, cut t * cut t = cut t ∧ IsSelfAdjoint (cut t)
  offset : ℝ → ℝ
  force : ∀ j t,
    H j t = offset t • (1 : Op x.H) +
      (-c.hbar/L * Real.sqrt j.val * h (t/L)) • (cut (t/L) * generator (t/L) * cut (t/L)) ∧
    ∀ v, 0 ≤ (⟪v,H j t v⟫_ℂ).re
  U : Fin P → ℝ → Unitary x.H x.H
  flight : ∀ j, ∀ t ∈ Set.Icc (L*start) (L*stop), ∀ v,
    let f := fun s => x.wait (L*start-s) (H j s (U j s v))
    IntervalIntegrable f volume (L*start) t ∧
    x.wait (L*start-t) (U j t v) = v + (-Complex.I/c.hbar) • (∫ s in L*start..t, f s)

theorem Arm.levels_positive (a : Arm w L) : 0 < a.P := by
  by_contra h
  have zero : a.P = 0 := Nat.eq_zero_of_not_pos h
  let _ : IsEmpty (Fin a.P) := ⟨fun j => (Nat.not_lt_zero j.val) (by simpa only [zero] using j.isLt)⟩
  simpa using a.normalized.1

def Arm.branch (a : Arm w L) (r : ℕ) : Op x.H :=
  if r < a.P then
    ∑ j, ((a.weights j / Real.sqrt a.P : ℝ) * cis (-2*Real.pi*r*j.val/a.P)) •
      unitaryOp (a.U j (L*a.stop))
  else 0

end QG.Canonical.Stations

namespace QG.Canonical.StationSources
open ScalarModel ScalarModel.Null StationPlacement

variable {c : Constants} {x : Realized c} {w : Field x}

/-- The full spatial support of the tensor, including every component. -/
def tensorSite (f : TT) : Set Space3 :=
  ⋃ i : Axis, ⋃ j : Axis, tsupport (f.val i j)

def frequencyTail (ε : ℝ) (U : Set Space3) (a : Amp) : Prop :=
  let tail : Amp := Uᶜ.indicator a
  Amplitude tail ∧ normAmp tail ≤ ε

def pairedCarriers (p : Space3) (width : ℝ) : Set Space3 :=
  Metric.ball p width ∪ Metric.ball (-p) width

structure Annulus where
  low : ℕ
  high : ℕ
  degrees : 2 ≤ low ∧ low ≤ high

def Annulus.band (A : Annulus) := Finset.Icc A.low A.high

/-- Approximation by the odd tensor harmonics in the specified angular band. -/
def angularTail (H : Harmonics) (ε : ℝ) (A : Annulus) (a : Amp) : Prop :=
  ∃ coeff : (l : ℕ) → Fin (2*l+1) → ℝ → ℂ,
    let approximation : Amp := fun p => Sum.elim (fun ij =>
      ∑ l ∈ A.band.attach, ∑ j : Fin (2*l.val+1), coeff l.val j ‖p‖ *
        (tensorHarmonic H
          ⟨.odd, l.val, j, fun _ => A.degrees.1.trans (Finset.mem_Icc.mp l.property).1⟩
          (direction p) ij.1 ij.2 : ℂ)) (fun _ => 0)
    Amplitude approximation ∧ Amplitude (a - approximation) ∧ normAmp (a - approximation) ≤ ε

/-- The physical number columns at an endpoint, with both real slots built
from compact TT modes on that endpoint's spatial support. -/
structure BumpFrame (w : Field x) where
  n : ℕ
  tensor : Fin n → TT
  frame : OscFrame w (Fin n)
  cut : Op x.H
  coefficients : ℝ → Fin n → Bool → ℝ

def BumpFrame.q (E : BumpFrame w) (K : ℝ) (j : Fin E.n) : Amp :=
  Real.sqrt (c.hbar/K) • amplitude c.hbar ((E.tensor j,0),0)

def BumpFrame.p (E : BumpFrame w) (K : ℝ) (j : Fin E.n) : Amp :=
  Real.sqrt (c.hbar*K) • amplitude c.hbar (0,E.tensor j,0)

def bumpDates (u : ℝ → ℝ) (d : ℝ) : Set ℝ :=
  tsupport (fun t => u (t-d))

inductive PilotSite (w : Field x) where
  | rim (tensor : TT) (center carrier : Space3)
  | grazing (y p : ℝ → Space3) (u : ℝ → ℝ) (date : Bool → ℝ) (endpoint : Bool → BumpFrame w)

end QG.Canonical.StationSources
