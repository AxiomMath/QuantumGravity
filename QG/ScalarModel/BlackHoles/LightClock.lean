import QG.ScalarModel.BlackHoles.Exposures

/-! Volume IV · Label smoothing, Jacobian isometry with both outputs and the two endpoint
conventions. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal ComplexOrder ComplexConjugate
namespace QG.ScalarModel

open scoped Classical Matrix.Norms.Frobenius
open Null
namespace BH
variable {c : Constants} {x : Realized c} {w : Field x}
variable {J : ℝ} {a : Pair J} {F : Barrier} {f : Factors x}

structure Travel (E : Exhaustion F) (s : Schedule) where
  density : ℕ → ℝ → ℝ
  evolution : ∀ j ≥ s.floor, density j 0 = 1 ∧
    ∀ y ∈ Set.Icc (0:ℝ) 200, HasDerivAt (density j) (-accepted (E.design j) (density j y)) y

variable {E : Exhaustion F} {s : Schedule} (b : Travel E s)
def smooth (d u : ℝ) := baseBump (u/d)/(d*∫ x, baseBump x)
def lightSource (e z q : ℝ) :=
  let m := e*(1-z)
  let kernel := smooth (Real.sqrt m)
  e*z/m*kernel q + (∫ v in (0:ℝ)..200*m^2, kernel (q-v) *
    (∑' j, s.χ j e ^ 2*accepted (E.design j) (b.density j (v/m^2))))/m^2

def ahead (p a : ℝ) :=
  if 0 ≤ a then 2*Real.log (1+a/p)+p/(p+a) else max 0 (1+a/p)
def opticalShift (e z v p : ℝ) :=
  let m := e*(1-z)
  let b₀ := e^(5/2:ℝ)/m
  2*e/m*Real.log (p/b₀) + ∫ q, (ahead p (v-q)-ahead b₀ (v-q))*lightSource b e z q

def path (l : Tag) (U v : ℝ) := opticalShift b (total l) (prompt l) v (U-v)
def lossRate (l : Tag) (U v : ℝ) := -deriv (path b l U) v

structure Optics (b : Travel E s) (l : Tag) where
  shut : ℝ → ℝ
  stage : ℝ → ℝ
  η : ℝ → ℝ
  smooth : (∀ n : ℕ, ContDiff ℝ n shut ∧ ContDiff ℝ n stage) ∧ step η 1 2
  window : tsupport shut ⊆ Set.Icc (K l/8) ((M l)^(5/2:ℝ)) ∧
    tsupport stage ⊆ Set.Icc (K l/4) ((M l)^(5/2:ℝ)/2) ∧
    (∀ p ∈ Set.Icc (K l/4) ((M l)^(5/2:ℝ)/2), shut p = 1) ∧
    ∀ p ∈ Set.Icc (K l/2) ((M l)^(5/2:ℝ)/3), stage p = 1
  slope : ∀ U v, stage (U-v) ≠ 0 → 1/(U-v) ≤ lossRate b l U v

variable {l : Tag} {b}
def Optics.coordinate (y : Optics b l) (U v : ℝ) :=
  v - y.shut (U-v)*y.η (U/(M l)^(3/2:ℝ))^2 * path b l U v
def optics (y : Optics b l) (U : ℝ) (g : Wave) (v : ℝ) :=
  let A := y.stage (U-v)*Real.arctan (y.η (U/(M l)^(3/2:ℝ))*Real.sqrt (lossRate b l U v))
  let a := Real.sqrt (deriv (y.coordinate U) v) • g (y.coordinate U v)
  (Real.cos A • a,Real.sin A • a)
def lossless (y : Optics b l) :=
  ∀ U ∈ Set.Icc (0:ℝ) (last l+2), (∀ v, 0 < deriv (y.coordinate U) v) ∧
    ∀ g : Wave, MemLp g 2 volume →
      (∫ v, ‖(optics y U g v).1‖^2 + ‖(optics y U g v).2‖^2) = ∫ v, ‖g v‖^2

variable {d : HighClock x f J} (Y : Analysis w a d) (b : Travel E d.s)
def lengthRead (i : Bool) (R w ρ : ℝ) :=
  let m := Mstar Y i R
  m*opticalShift b (Y.center i R) (Zstar Y i R) ((w-origin Y i R)/m) (ρ/m)
def nominal (R t w : ℝ) := (t-w)/R

def endpoints (i : Bool) (R t w y : ℝ) :=
  let u := max w (R^(5/4:ℝ))
  let lo := R^(3/2:ℝ)/64
  let f := fun a => a + lengthRead Y b i R u a
  y ∈ Set.Icc lo t ∧ (if t-u ≤ f lo then y = lo else f y = t)

def interiorTimes (R t ε : ℝ) := Set.Icc (ε*R^3) (t-ε*R^3)
def rayRegion (R : ℝ) := Set.Icc (R^(7/4:ℝ)) (2*R^(13/4:ℝ))

structure NullDates (Y : Analysis w a d) (b : Travel E d.s) (i : Bool) (R : ℝ) where
  g : Base
  areaR : Radial
  isotropic : ∀ p, 0 < p.2 → g p 1 1 = (areaR p/p.2)^2 ∧ (g p).det < 0
  norm : ∀ t, Tendsto (fun ρ => g (t,ρ)) atTop (𝓝 !![-1,0;0,1]) ∧
    Tendsto (fun ρ => ρ*(1-F₂ g areaR (t,ρ))/2) atTop (𝓝 (Y.center i R))
  τ : ℝ → ℝ → ℝ
  rays : ∀ w, let a := (Y.center i R)^(5/2:ℝ)
              τ w a = w+a ∧ (∀ u ∈ rayRegion R,
                0 < deriv (τ w) u ∧ sqLength (g (τ w u,u)) (deriv (τ w) u,1) = 0)
  endpoint : ℝ → ℝ → ℝ
  hit : ∀ t w, t-w ∈ Set.Icc (2*R^(7/4:ℝ)) (R^(13/4:ℝ)) →
    endpoint t w ∈ rayRegion R ∧ τ w (endpoint t w) = t

def RayTest {Y : Analysis w a d} {b : Travel E d.s} {i : Bool} {R : ℝ}
    (D : NullDates Y b i R) (ret : ℝ → ℝ) (w ε : ℝ) :=
  (∀ ρ ∈ rayRegion R, |D.τ w ρ - (w+ρ+lengthRead Y b i R w ρ)| ≤ R^(7/8+ε)) ∧
  ∃ a ∈ rayRegion R, let p := (D.τ w a,a)
                     D.areaR p = R^(25/8:ℝ) ∧
                       |D.areaR p*(1-F₂ D.g D.areaR p)/2-ret w| ≤ R^(-9/8+ε)

end BH
end QG.ScalarModel
