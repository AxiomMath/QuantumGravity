import QG.ScalarModel.BlackHoles.StaticWave

/-! Volume IV · Characteristic solution per actual mass label, including the polar
constant, same affine line and reflected wave. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal ComplexOrder ComplexConjugate
namespace QG.ScalarModel

open scoped Classical Matrix.Norms.Frobenius
open Null
namespace BH
variable {c : Constants} {x : Realized c} {w : Field x}

variable {d : Taper} (S : Static d)
def Iprofile (x : ℝ) := -∫ y in Set.Ioi x, 4*Real.pi*y^2*(S.S y).1 0 0
def Jprofile (x : ℝ) := -∫ y in Set.Ioi x,
  (4*Real.pi*y*((S.S y).1 1 1 - (S.S y).1 0 0) - statRate d*y*deriv S.b y)/(1-2/y)

def pos (m : ℝ → ℝ) (p : Plane) := p.2/m p.1
def fieldN (m : ℝ → ℝ) (p : Plane) := Real.exp (Jprofile S (pos m p)/(m p.1)^2)
def fieldF (m : ℝ → ℝ) (p : Plane) :=
  1-2/(pos m p) + 2*Iprofile S (pos m p)/((m p.1)^2 * pos m p)
def background (m : ℝ → ℝ) := baseMetric (fieldN S m) (fieldF S m) (S.b ∘ pos m)

def legendre (l : ℕ) (x : ℝ) :=
  iteratedDeriv l (fun t : ℝ => (t^2-1)^l) x / ((2:ℝ)^l*l.factorial)
def jin (k v : ℝ) := Real.sqrt (k/(4*Real.pi)) * cis (-k*v)
def shock (m : ℝ) (l : ℕ) (k x : ℝ) :=
  ∫ v in (-2*m*x)..0, legendre l (1+v/(m*x))*jin k v

def polarJoin (m : ℝ) (l : ℕ) (f : ℝ → ℝ) (k x : ℝ) :=
  let σ := 6/((l:ℝ)*(l+1)-2)
  let g := 2*σ/(x+σ)
  let H := shock m l k
  H x - x*g*(∫ y in Set.Ioi x, H y/(y:ℂ)^2) + g*(∫ y, f y*H y)

def smoothDensity (p : ℝ → ℝ) (a b : ℝ) :=
  (∀ j : ℕ, ContDiff ℝ j p) ∧ (∀ u, 0 ≤ p u) ∧ (∫ u, p u) = 1 ∧
    tsupport p ⊆ Set.Ioo a b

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
  next : ∀ σ ≥ -1, HasDerivAt mark (m (t σ)) σ

abbrev Modes := Multiplet → ℝ → Plane → ℂ
def Xderiv (v : Radial) (ψ : Plane → ℂ) (q : Plane) :=
  fderiv ℝ ψ q (1,v q)

variable {l : Tag} {S} (h : Trial S l)
def waveEquation (Ψ : Modes) :=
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

def outCurrent (Ψ : Modes) (i : Multiplet) (k σ : ℝ) :=
  let q := (σ,d.D)
  (-h.speed q) • fderiv ℝ (Ψ i k ∘ h.u) q (0,1)

abbrev Excess := Multiplet → ℝ → ℝ → ℂ

def subtractVacuum (A : ℝ → Wave) (N : ℝ → ℝ → ℂ) :=
  Continuous (Function.uncurry N) ∧ ∀ v u, v ≠ u →
    Tendsto (fun ε : ℝ => ∫ k in Set.Ioi (0:ℝ), Real.exp (-ε*k) *
    (A k v * conj (A k u) - jin k v * conj (jin k u))) (𝓝[>] 0) (𝓝 (N v u))

def waveStress (Ψ : Modes) (T : Plane → Stress) :=
  ∃ Y : Multiplet → Plane → Stress,
    (∀ i ∈ d.list, wavePressure d.ζ i.1 i.2 (background S h.m) Prod.snd h.patch
      (realCovariance (Ψ i) 0) (Y i)) ∧
    ∀ p ∈ h.patch, T p = continued S.correction (background S h.m) Prod.snd p +
      ∑ i ∈ d.list, Y i p

def ρ (u : ℝ) := h.m (M l*u)/M l

structure Currents (h : Trial S l) where
  Ψ : Modes
  propagation : waveEquation h Ψ
  N : Excess
  A : ∀ i ∈ d.list, subtractVacuum (outCurrent h Ψ i) (N i)
  angle : ℝ → ℝ
  θ : ℝ → ℝ
  turnOn : step θ 1 2 ∧ ∀ v, angle v = Real.pi/2 * θ (v/K l) * θ ((last l-v)/K l)
  excess : Excess
  splice : ∀ i ∈ d.list, subtractVacuum (fun k v =>
    (ρ h v)⁻¹ • outCurrent h Ψ i k (h.η (M l*v))) (excess i)
  ports : Multiplet → ℝ → Matrix (Fin 3) (Fin 3) ℝ
  loss : ∀ i k,
    (ports i k).transpose * ports i k = 1 ∧ ports i (-k) = ports i k ∧
    (fun j => ports i k j 0) = ![amplitudeOpen d i k,d.σ k*Real.cos (d.angle i),d.cosPort k]
  pressure : Plane → Stress
  reading : waveStress h Ψ pressure

end BH
end QG.ScalarModel
