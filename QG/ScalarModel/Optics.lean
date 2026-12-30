import QG.ScalarModel.NullProfiles
import QG.ScalarModel.Causal

/-! Volume III · Optical area at common affine stops, and identification of the Cauchy
inverse by its linear traces. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal ComplexOrder ComplexConjugate
namespace QG.ScalarModel

open scoped Matrix.Norms.Frobenius
namespace Null
variable {c : Constants} {x : Realized c}

def geodesic (g : Metric4) (u : ℝ → Four) (D : Set ℝ) : Prop :=
  (∀ n : ℕ, ContDiffOn ℝ n u D) ∧ ∀ t ∈ D, ∀ i,
    at4 (iteratedDeriv 2 u t) i +
      ∑ j, ∑ k, connection g (u t) i j k * at4 (deriv u t) j * at4 (deriv u t) k = 0

abbrev Rays := Space3 → ℝ → Four

def screenMetric (g : Metric4) (U : Rays) (t : ℝ) (n : Space3) : Mat3 :=
  let v := fun i => fderiv ℝ (fun m => U m t) n (axis i - n i • n)
  Matrix.of fun i j => metricPair (g (U n t)) (v i) (v j)

def radiusSq (g : Metric4) (U : Rays) (t : ℝ) (n : Space3) :=
  Real.sqrt ((screenMetric g U t n + 1 - Project n).det)

def shape (g : Metric4) (U : Rays) (n : Space3) (t : ℝ) : Mat3 :=
  (radiusSq g U t n)⁻¹ • screenMetric g U t n + 1 - Project n

def coneCondition (c : Constants) (g : Metric4) (φ : Function4) (tip : Four) (B : ℝ)
    (U : Rays) : Prop :=
  ∃ E : Four →ₗ[ℝ] Four, (∀ v w, metricPair (g tip) (E v) (E w) = minkowski v w) ∧
    0 < (E (1,0)).1 ∧ (∀ m : ℕ, ContDiffOn ℝ m (Function.uncurry U)
      ({n : Space3 | 0 < ‖n‖} ×ˢ Set.Icc 0 B)) ∧
    ∀ n : Space3, ‖n‖ = 1 → U n 0 = tip ∧ deriv (U n) 0 = E (-1,n) ∧
      geodesic g (U n) (Set.Icc 0 B) ∧
      ∀ t ∈ Set.Ioc 0 B, 0 < radiusSq g U t n ∧
        let R := fun s => Real.sqrt (radiusSq g U s n)
        let C := shape g U n
        let P := (deriv (φ ∘ U n) t)^2 + ((C t)⁻¹ * deriv C t * (C t)⁻¹ * deriv C t).trace /
          c.kappa^2
        iteratedDeriv 2 R t = -4 * Real.pi * c.G * R t * P

def area (g : Metric4) (U : Rays) (B : ℝ) := ∫ n : Angle, radiusSq g U B n.val ∂solid

def variationTrace (c : Constants) (H : Harmonics) (g : ℝ → Metric4) (φ : ℝ → Function4)
    (U : ℝ → Rays) (t : ℝ) (j : ModeIndex) :=
  if j.type = .scalar then
    t * readScalar H j (fun n => deriv (fun a => φ a (U a n t)) 0)
  else
    t / c.kappa * readTensor H j (fun n => deriv (fun a => shape (g a) (U a) n t) 0)

variable (e : Background x)

def WeakBundle (H : Harmonics) (I : Band) (Y : Profile) (f : Amp) (U : ℝ → Rays) :=
  let y := toEnergy c f
  let g := fun a : ℝ => metricPath c e.lift (e.flow (a • y))
  let φ := fun a : ℝ => scalarPath (e.flow (a • y))
  let tip : Four := (2*I.center,0)
  (∀ n t, U 0 n t = tip + t • ((-1:ℝ),n)) ∧
    ∀ B > (0 : ℝ), (∀ᶠ a in 𝓝 (0:ℝ), inBall e.radius (a • y) ∧
      coneCondition c (g a) (φ a) tip B (U a)) ∧
    ∀ t ∈ Set.Ioc 0 B, ∀ j, variationTrace c H g φ U t j = Y j t

def loss (I : Band) (f : Amp) (U : ℝ → Rays) (a : ℝ) :=
  4*Real.pi*I.B^2 -
    area (metricPath c e.lift (e.flow (a • toEnergy c f))) (U a) I.B

structure FlatInverse (e : Background x) (H : Harmonics) (I : Band) where
  inverse : Profile → Amp
  bundle : Profile → ℝ → Rays
  realLinear : ∀ F G, smoothList F I.range → smoothList G I.range → ∀ a : ℝ,
    inverse (transformShape (a • F + G)) =ᵐ[volume]
      a • inverse (transformShape F) + inverse (transformShape G)
  norm : ∀ F G, smoothList F I.range → smoothList G I.range →
    pairAmp (inverse (transformShape F)) (inverse (transformShape G)) =
      shearGram (transformShape F) (transformShape G) / c.hbar
  traces : ∀ Y, smoothList Y I.range →
    let f := inverse (transformShape Y)
    Amplitude f ∧ SmoothEnergy (toEnergy c f) ∧ WeakBundle e H I Y f (bundle Y)

variable {e} {H : Harmonics} {I : Band} (B : FlatInverse e H I)
def FlatInverse.test (Y : Profile) := B.inverse (transformShape Y)

def FlatInverse.areaLoss (Y : Profile) (L : ℝ) :=
  L^2 * loss e I (B.test Y) (B.bundle Y) (1/L)

end Null
end QG.ScalarModel
