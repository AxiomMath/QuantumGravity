import QG.Cosmology.Canonical.CutPhase

/-! Volume VI, `sp:VI:flow:plain`, `sp:VI:flow:fill`, `sp:VI:flow:wick-pulse` (VI.2.36)
and `sp:VI:flow:lastwick`. The Fourier arguments of the two potential terms are physical
configuration entries. The correction of the mixed vertex uses its own dyadic spatial
radius. -/

noncomputable section
open MeasureTheory
open scoped InnerProductSpace Classical
namespace QG.Canonical.DS
open ScalarModel ScalarModel.DS

def spatialRow (q : Amp) : Row := fun b y =>
  (2 * Real.pi) ^ (-3/2 : ℝ) * (∫ k, cis ⟪k,y⟫_ℝ * q k b).re

structure WickProfile where
  phase : PhaseProfile
  window : ℝ → ℝ
  spatial : Step 1 2 (1-window)
  switch : ℝ → ℝ
  energy : Step 1 2 switch
  transition : ℝ → ℝ
  timing : Step 1 2 transition
  dyadicWeight : ℝ → ℝ
  smooth : ∀ j : ℕ, ContDiff ℝ j dyadicWeight
  support : tsupport dyadicWeight ⊆ Set.Ioo (1/2) 2
  positive : ∀ k, 0 ≤ dyadicWeight k
  partition : ∀ k > (0:ℝ), HasSum (fun j : ℤ => dyadicWeight (k / 2^j)) 1
  edge : ℝ → ℝ
  boundary : Step 1 2 edge
  rise : ℝ → ℝ
  ratio : Step (1/2) 1 rise

namespace WickProfile

variable (d : WickProfile) (e : ScalarModel.DS.Chart) (L w : ℝ)

def onset := 2*e.f.early + Real.exp (Real.sqrt (Real.log L))
def blend (b : ℝ) := d.transition (b / onset e L)
def side (r p : ℝ) := d.rise (m L * p/r) * d.rise (m L * r/p)

def multiplier (r k p q : ℝ) :=
  d.dyadicWeight (k/r) * d.side L r p * d.side L r q *
    (1 - d.phase.lowAt L k * d.phase.lowAt L p * d.phase.lowAt L q) *
    d.edge (w/k) * d.edge (w/p) * d.edge (w/q)

theorem filled {r : ℝ} (h : d.phase.lowAt L r = 0)
    (h₁ : d.side L r r = 1) (h₂ : d.edge (w/r) = 1) :
    d.multiplier L w r r r r = d.dyadicWeight (r/r) := by
  simp [multiplier, h, h₁, h₂]

/-- The two Fourier gradients cancel the minus sign of the mixed contraction. -/
def vertex (r : ℝ) (Q : Amp) (X : Space3) (v : Space3 × Space3 × Space3) : ℂ :=
  let k := v.1
  let p := v.2.1
  let q := v.2.2
  let c := d.multiplier L w r ‖k‖ ‖p‖ ‖q‖ * d.window (r * ‖X‖ / m L ^ 4) /
    (2 * (2*Real.pi)^(9/2:ℝ))
  c * cis ⟪k+p+q,X⟫_ℝ * Q p sc * Q q sc *
    ∑ i, ∑ j, Q k (tt i j) * (p i * q j : ℝ)

def filling (Q : Amp) :=
  ∑' j : ℤ, (∫ X, ∫ v, d.vertex L w (2^j) Q X v).re

def potential (C : Finset Space3) (Q : Amp) :=
  cubic (rho L d.window C) (spatialRow (weightedAmp Q fun k => d.phase.lowAt L ‖k‖)) +
    d.filling L w Q

def primitivePlus (C : Finset Space3) (u : ℝ) (f : Amp) :=
  let q := (framed e.f u f).1
  ∫ s in (1:ℝ)..(1-u)⁻¹, e.f.ζ s *
    d.potential L w C (weightedAmp q fun k => e.f.low (‖k‖ / s))

/-- Hubble derivative of the blend. The primitive is neither differentiated
here nor multiplied by the unblended weight. -/
def pulse (C : Finset Space3) (u : ℝ) (f : Amp) :=
  let b := (1-u)⁻¹
  (-(b * deriv (d.blend e L) b)) * d.primitivePlus e L w C u f / L

/-- Fourier kernel of the Gaussian sandwich. The input is already screened.
The external TT projection is the real matrix acting on complex components. -/
def gaussian (M : ℝ) (f : Amp) : Amp := fun k b =>
  let g := fun r : ℝ => Real.exp (-(r^2 + (r⁻¹)^2) / M^2)
  let c : ℝ := (M / (2*Real.sqrt Real.pi))^3 * g ‖k‖
  (c : ℂ) * ∫ l : Space3, (Real.exp (-(M^2 * ‖k-l‖^2)/4) * g ‖l‖ : ℝ) *
    ∑ j, (polar j k b : ℂ) * f l j

def initialQuartic (u : ℝ) (f : Amp) :=
  let h := restrictTo (Set.Ioo 0 w) f
  let v := framed e.f u h
  let s := framed e.f u (gaussian (m L) h)
  let mix := fun g z : Amp => spatialRow (fun k b =>
    if b = sc then z k b else gaussian (m L) g k b)
  let q := mix v.1 s.1
  let p := (1-u) • mix v.2 s.2
  iteratedDeriv 4 (fun t : ℝ => (E e (t • q) (t • p) - quadratic (t • q) (t • p)) /
    (1-u)) 0 / 24

def finalWick (last u : ℝ) (f : Amp) :=
  let z := gaussian (m L) (restrictTo (Set.Ioo 0 last) f)
  let h := fun t : ℝ => (1-u) * interaction e u (t • z)
  iteratedDeriv 3 h 0 / (6*L) + iteratedDeriv 4 h 0 / (24*L^2)

def symbol (last : ℝ) (C : Finset Space3) (u : ℝ) (f : Amp) :=
  let b := (1-u)⁻¹
  let θ := d.blend e L b
  (1-θ) * (b * d.potential L w C (framed e.f u f).1 / L +
    initialQuartic e L w u f / L^2) +
    θ * finalWick e L last u f + d.pulse e L w C u f

end WickProfile

structure WickCorrection {H : Hilbert} (F : Fock H 1) (p : Plane)
    (L u w last : ℝ) (C : Finset Space3) (b : Switch F L w) where
  recipe : WickProfile
  energy : b.c = recipe.switch
  pass : 2*m L^11 ≤ w
  W : Op H
  action : wick F b.S W (recipe.symbol p.e L w last C u)
  lowModes : outside F (Set.Ioo 0 w) W

end QG.Canonical.DS
