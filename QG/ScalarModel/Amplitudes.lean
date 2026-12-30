import QG.ScalarModel.Realization

/-! Volume II · Completed labels, strong fields, energy variables and exact signed
products. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal ComplexOrder ComplexConjugate
namespace QG.ScalarModel

open scoped Classical
variable {c : Constants} {x : Realized c} {H : Hilbert}

def weightedAmp (f : Amp) (w : Space3 → ℝ) : Amp := fun k => w k • f k

def toEnergy (c : Constants) (f : Amp) := weightedAmp f fun k => Real.sqrt (c.hbar * ‖k‖)
def toAmp (c : Constants) (y : Amp) := weightedAmp y fun k => (Real.sqrt (c.hbar * ‖k‖))⁻¹
def energyData (c : Constants) (z : Label) := toEnergy c (amplitude c.hbar z)
def ell (c : Constants) (f y : Amp) := 2 * (pairAmp y (toAmp c f)).im
def sq (f : Amp) (k : Space3) : ℝ := ∑ a, ‖f k a‖ ^ 2
def flux (y : Amp) : Space3 := ∫ k, (sq y k / ‖k‖) • k

def bracket (k : Space3) := Real.sqrt (1 + ‖k‖ ^ 2)
def xWeight (m : ℕ) (y : Amp) := weightedAmp y fun k => bracket k ^ m
def xNorm (m : ℕ) (y : Amp) := normAmp (xWeight m y)
def X (m : ℕ) (y : Amp) : Prop := Amplitude (xWeight m y)
def SmoothEnergy (y : Amp) : Prop := ∀ m, X m y

def probeWeight (c : Constants) (m : ℕ) (f : Amp) : Amp :=
  weightedAmp f fun k => (1 + c.hbar * ‖k‖) ^ m * (1 + (Real.sqrt (c.hbar * ‖k‖))⁻¹)

def Probe (c : Constants) (f : Amp) : Prop :=
  Amplitude f ∧ ∀ m, Amplitude (probeWeight c m f)

def Annular (f : Amp) : Prop :=
  Amplitude f ∧ (∀ i (m : ℕ), ContDiff ℝ m (fun k => f k i)) ∧
    ∃ a b : ℝ, 0 < a ∧ a < b ∧ ∀ k, ‖k‖ ∉ Set.Icc a b → f k = 0

def ScalarOnly (f : Amp) : Prop := ∀ᵐ k ∂volume, ∀ i j, f k (tt i j) = 0
def TensorOnly (f : Amp) : Prop := ∀ᵐ k ∂volume, f k sc = 0

def L2Limit {ι : Type} (l : Filter ι) (f : ι → Amp) (g : Amp) : Prop :=
  Amplitude g ∧ (∀ᶠ i in l, Amplitude (f i)) ∧ Tendsto (fun i => normAmp (f i - g)) l (𝓝 0)

def cis (a : ℝ) : ℂ := Complex.exp (Complex.I * a)
def ev (v : H.E) (A : Op H) : ℂ := ⟪v, A v⟫_ℂ
def shifted (A : Spectrum H) (a : ℝ) := A.mult (fun t => ↑(t - a))

def firstMoment {X : Type} [MeasurableSpace X] (μ : Measure X) (f : X → ℝ) : ℝ :=
  ∫ z, f z ∂μ

def rawMean (A : Spectrum H) (v : H.E) := firstMoment (A.law v) id
def rms (A : Spectrum H) (v : H.E) (a : ℝ) (δ : ℝ) : Prop :=
  ∃ w, Graph A.operator v w ∧ ‖w - a • v‖ < δ

def lowerWeight (A : Spectrum H) (q : ℝ) := A.bounded (fun e => ↑((1 + max 0 e) ^ (-q)))

def moment (A : Spectrum H) (ρ : Density H.E) (p : ℝ) : ℝ≥0∞ :=
  ∑' j, ∫⁻ e, ENNReal.ofReal ((1 + max e 0) ^ p) ∂A.law (ρ.vec j)

/-- The extension is fixed by the physical translations on Schwartz data.
Ordinary D occurs separately and has its own Stone generator. -/
structure Field (x : Realized c) where
  W : Amp → Unitary x.H x.H
  Φ : Amp → Spectrum x.H
  freeΦ : Amp → Spectrum x.H
  extend : ∀ z, W (amplitude c.hbar z) = x.kick z
  dense : ∀ f, Amplitude f → ∃ z : ℕ → Label, L2Limit atTop (amplitude c.hbar ∘ z) f
  strong : ∀ f g, L2Limit (atTop : Filter ℕ) f g → ∀ v, Tendsto
    (fun j => W (f j) v) atTop (𝓝 (W g v))
  physical : ∀ f, Amplitude f → Stone (Φ f) fun t => W (t • f)
  ordinary : ∀ f, Amplitude f → Stone (freeΦ f) fun t => x.F.D (t • f)

abbrev History := List (Label × ℝ)
def duration (d : History) : ℝ := (d.map Prod.snd).sum
def scaled (b : ℝ) (d : History) : History := d.map fun e => (b • e.1, e.2)
def Forward (d : History) : Prop := ∀ e ∈ d, 0 ≤ e.2

def run (w : Field x) (L : ℝ) (d : History) : Unitary x.H x.H :=
  d.foldl (fun P e =>
    (P.trans (w.W (L • dilate L (amplitude c.hbar e.1)))).trans (x.wait (L * e.2)))
    (LinearIsometryEquiv.refl ℂ x.H.E)

def prefixAt (d : History) (i : ℕ) (s : ℝ) : History :=
  d.take i ++ ((d.drop i).take 1).map fun e => (e.1, s * e.2)

/-- The empty prefix and the two endpoints s=0,1 give both faces of each kick.
A mark in a reversed wait has the same affine parameter. -/
def Mark (d h : History) : Prop :=
  h = [] ∨ ∃ i < d.length, ∃ s ∈ Set.Icc (0 : ℝ) 1, h = prefixAt d i s

def responseProbe (L : ℝ) (f : Amp) : Amp := L⁻¹ • dilate L f

def returned (w : Field x) (L : ℝ) (d : History) (f : Amp) : Op x.H :=
  pullOp (run w L d) (unitaryOp (w.W f))

def comoving (x : Realized c) (L : ℝ) (O : Op x.H) := pullOp (x.F.scaling L) O

def chargeRms (x : Realized c) (v : x.H.E) (m : Four) (δ : ℝ) : Prop :=
  rms x.D.energy v m.1 δ ∧ ∀ i, ∃ w, Graph (x.C.momentum i) v w ∧ ‖w - m.2 i • v‖ < δ

def StrongStar {ι : Type} (l : Filter ι) (B : ι → Op H) : Prop :=
  ∀ v, Tendsto (fun i => B i v) l (𝓝 0) ∧ Tendsto (fun i => (B i).adjoint v) l (𝓝 0)

theorem emptyRun (w : Field x) (L : ℝ) (v : x.H.E) : run w L [] v = v := rfl

end QG.ScalarModel
