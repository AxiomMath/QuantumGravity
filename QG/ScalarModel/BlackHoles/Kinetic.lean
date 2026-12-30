import QG.ScalarModel.BlackHoles.Eyes

/-! Volume V · Spatial and frequency projections, large subspaces and fixed blocks at an
occupied mass. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal ComplexOrder ComplexConjugate
namespace QG.ScalarModel

open scoped Classical Matrix.Norms.Frobenius
open Null
namespace BH
variable {c : Constants} {x : Realized c} {w : Field x}
variable {J : ℝ} {a : Pair J} {F : Barrier} {f : Factors x}
variable {B : BH.System w f J F} {i : Bool} {R κ : ℝ}

open RecordTape Page
namespace IdleLaw
variable {b : Radius} {p : Body.Calibration b} {Y : Body.Assignment f p}
variable {T : Table B} {D : Placement Y T} {A : Occupation B} {h : R ≥ A.first}
variable {L : Chart D} {N : Link D L}

structure Zone (b : Radius) where
  low : ℝ
  high : ℝ
  openSet : 0 ≤ low ∧ low < high ∧ high ≤ dagger b.b
  proper : low > 0 ∨ high < dagger b.b

def Zone.share (z : Zone b) := (z.high^3-z.low^3)/(dagger b.b)^3
def Zone.interior (z : Zone b) :=
  {y : Space3 | (z.low = 0 ∨ z.low < ‖y‖) ∧ ‖y‖ < z.high}

def kinetic (p : Body.Calibration b) (M : ℝ) := (M/Body.kappa p true)^(2/3:ℝ)
def volumeEntropy (M : ℝ) := 4*Real.pi*M^2

def spatial (f : Amp) (η : ℝ → ℝ) (K : ℝ) (a : Component) (y : Space3) :=
  (∫ k, cis ⟪k,y⟫_ℝ * η (‖k‖/K) * f k a)/Real.sqrt ((2*Real.pi)^3)
def radialForm (η : ℝ → ℝ) (χ : Function3) (K : ℝ) (f g : Amp) :=
  ∫ y, ∑ a, χ y^2*conj (spatial f η K a y)*spatial g η K a y

def plate {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (g : Y → ℝ) (I : Set Y) (ε : ℝ) :=
  (∀ j : ℕ, ContDiff ℝ j g) ∧ tsupport g ⊆ I ∧
    (∀ t, g t ∈ Set.Icc 0 1) ∧ ∀ t, Metric.ball t ε ⊆ I → g t = 1

def modesAbove (η : ℝ → ℝ) (χ : Function3) (K M : ℝ) (d : BankMode x) :=
  ∃ g : Fin d.n → Amp,
    (∀ j, Amplitude (g j) ∧ d.f j =ᵐ[volume] dilate (length c M) (g j) ∧
      ∃ eigen ∈ Set.Icc (1/2:ℝ) 1, ∀ f, Amplitude f →
        radialForm η χ K f (g j) = eigen * pairAmp f (g j)) ∧
    ∀ f, Amplitude f → 0 < normAmp f → (∀ j, pairAmp (g j) f = 0) →
      (radialForm η χ K f f).re < (pairAmp f f).re/2

def contained (d e : BankMode x) :=
  ∀ i, d.f i =ᵐ[volume] e.P (d.f i)
def region (p : Body.Calibration b) (z : Zone b) (M : ℝ) (I : Band) :=
  3*(4*Real.pi/3*(z.high^3-z.low^3))/(2*Real.pi^2) *
    (∫ t in I.A..I.B, t^2) * (kinetic p M)^3

structure InteriorRead (p : Body.Calibration b) (z : Zone b)
    (M R ε : ℝ) (I : Finset Band) where
  modes : BankMode x
  χ : Function3
  collar : plate χ z.interior ε
  η : Band → ℝ → ℝ
  sub : Band → BankMode x
  bands : ∀ j ∈ I, plate (η j) j.range ε ∧
    modesAbove (η j) χ (kinetic p M) M (sub j) ∧ contained (sub j) modes ∧
    |((sub j).n:ℝ)-region p z M j| ≤ ε*R^2
  full : modes.n = ∑ j ∈ I, (sub j).n
  read : Channel x.H x.H
  ideal : modes.extract ⌈R^6⌉₊ read.pull
  real : Channel x.H x.H
  access : Accessible (supportedLabels x {y | (c.length*M)⁻¹ • y ∈ z.interior}) real.pull

variable {n : ℕ}
def productThermal (x : Realized c) (g : Fin n → Amp) (z : ℝ) (σ : State x.H) :=
  ∀ t, σ.read (unitaryOp (x.F.D (linearAxis g t))) =
    Real.exp (-(1+2*z)*(∑ i, ‖t i‖^2)/4)

def averageBlocks (d : BankMode x) (ρ : State x.H) (n : ℕ) (z ε : ℝ) :=
  ∀ (m : ℕ) (ι : Fin m × Fin n ↪ Fin d.n), d.n < m*n+n →
    ∃ σ : Fin m → State x.H, (∀ j, productThermal x (fun i => d.f (ι (j,i))) z (σ j)) ∧
      ∑ j, predual ρ (σ j)
        (generated (Set.range fun t : Phases n =>
          unitaryOp (x.F.D (linearAxis (fun i => d.f (ι (j,i))) t)))) ≤ m*ε

def readKinetic (d : BankMode x) (ρ : State x.H) (m n : ℕ) (z ε : ℝ) :=
  averageBlocks d ρ n z ε ∧
  (∑' i, ∫⁻ u, ENNReal.ofReal (|u/d.n-z|^m) ∂x.F.number.law (ρ.vec i)) ≤ ENNReal.ofReal ε

def thin (A : Occupation B) (p : Body.Calibration b) :=
  ∀ (z₀ : Zone b) u, 0 < u → ∀ m : ℕ, 0 < m → ∀ n : ℕ, 0 < n → ∀ η > (0:ℝ), ∀ γ > (0:ℝ),
    ∀ᶠ d in 𝓝[>] (0:ℝ), ∀ c₀ > (0:ℝ), ∀ᶠ ε in 𝓝[>] (0:ℝ),
    ∀ᶠ R in atTop, ∀ h : R ≥ A.first, ∀ i y,
      y ∈ Set.Icc (pageDate B.pair F i-ε) (extinction B.pair F i-γ) →
      ∀ j : Band, j.center = u → j.width = d →
      let M := R*z B.pair F i y
      ∃ D : InteriorRead (x := x) p z₀ M R ε {j},
        ErrorLE (isometry (actualAt A i h (R^3*y)) ∘ D.real.pull)
          (isometry (actualAt A i h (R^3*y)) ∘ D.read.pull) (R^(-1/η)) ∧
        ∀ e, contained e D.modes → c₀*kinetic p M ^3 ≤ e.n →
        ∀ ρ, ∃ Φ σ, e.extract ⌈R^6⌉₊ Φ ∧
          Reduced (isometry (actualAt A i h (R^3*y)) ∘ Φ) ρ σ ∧
          readKinetic e σ m n (Body.occupation (dagger b.b) u) η

end IdleLaw

end BH
end QG.ScalarModel
