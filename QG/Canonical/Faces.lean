import QG.ScalarModel.FaceInverse
import QG.Canonical.Evolution
import QG.Canonical.ConeGauge
import QG.Canonical.AreaSource
import QG.Canonical.FlatCone

/-! Theorem 8 · Area loss and the entropy comparison on the two null faces, with the
inverse on physical preparations. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal ComplexOrder ComplexConjugate
open scoped Classical Matrix.Norms.Frobenius
namespace QG.Canonical
open QG.ScalarModel

section Optics
namespace Null
open QG.ScalarModel.Null
variable {c : Constants} {x : Realized c}

variable (e : Background x)

def WeakBundle (H : Harmonics) (I : Band) (Y : Profile) (f : Amp) (U : ℝ → Rays) :=
  let y := toEnergy c f
  let g := fun a : ℝ => metricPath c e.lift (e.flow (a • y))
  let φ := fun a : ℝ => scalarPath (e.flow (a • y))
  let tip : Four := (2*I.center,0)
  (∀ n t, U 0 n t = tip + t • ((-1:ℝ),n)) ∧
    AreaSource.MatchedSky g tip U ∧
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
  duality : FlatCone.Duality c H I inverse
  finite : ∀ Y, smoothList Y I.range →
    let f := inverse (transformShape Y)
    Amplitude f ∧ Amplitude (toEnergy c f)
  traces : ∀ Y, smoothList Y I.range →
    let f := inverse (transformShape Y)
    SmoothEnergy (toEnergy c f) → WeakBundle e H I Y f (bundle Y)

variable {e} {H : Harmonics} {I : Band} (B : FlatInverse e H I)
def FlatInverse.test (Y : Profile) := B.inverse (transformShape Y)

def FlatInverse.Admitted (Y : Profile) : Prop :=
  smoothList Y I.range ∧ SmoothEnergy (toEnergy c (B.test Y))

def FlatInverse.areaLoss (Y : Profile) (L : ℝ) :=
  L^2 * loss e I (B.test Y) (B.bundle Y) (1/L)

end Null

end Optics

section AreaSlope
variable {c : Constants} {x : Realized c} {e : Background x}
namespace Null
open QG.ScalarModel.Null

variable {H : Harmonics} {I : Band} (w : Field x) (B : FlatInverse e H I)

def intervalRead (L : ℝ) (Y : Profile) := unitaryOp (w.W (dilate L (B.test Y)))

def intervalAlgebra (S : Set Species) (L : ℝ) :=
  generated {A | ∃ Y, chosen S Y ∧ smoothList Y I.range ∧ A = intervalRead w B L Y}

def physicalFrames (S : Set Species) (L : ℝ)
    (F : Corners x.H (intervalAlgebra w B S L)) : Prop :=
  ∀ n, ∃ V : Submodule ℝ Profile, Module.Finite ℝ V ∧
    (∀ Y ∈ V, smoothList Y I.range ∧ chosen S Y ∧
      ((∀ Z ∈ V, (pairAmp (B.test Y) (B.test Z)).im = 0) → Y = 0)) ∧
    Set.range (F.view n).left.pull =
      generated {A | ∃ Y ∈ V, A = intervalRead w B L Y}

def areaRead (S : Set Species) (L : ℝ) (ρ : State x.H) (s k : ℝ) :=
  ∃ ω : State x.H, (∀ A, ω.read A = ev x.o A) ∧
  (∃ F, physicalFrames w B S L F) ∧
  ∀ F, physicalFrames w B S L F → ∃ D, FrameSubtraction F ρ ω s k D

def displaced (L : ℝ) (Y : Profile) (ρ : State x.H) :=
  ∀ A, ρ.read A = ev (intervalRead w B L Y x.o) A

def hiddenLetter (S : Set Species) (Y : Profile) (L : ℝ)
    (s : ℝ → ℝ) (d : ℝ) : Prop :=
  ∃ σ, displaced w B L Y σ ∧ areaRead w B S L σ 0 d ∧
  ∀ p ∈ Set.Icc (0:ℝ) 1, ∃ ρ : State x.H,
    (∀ A, ρ.read A = (1-p:ℝ) * ev x.o A + p * σ.read A) ∧
    areaRead w B S L ρ (s p) (p*d)

def RarePrior (S : Set Species) (Y : Profile) (Gm : ℝ) :=
  let a := 8*Real.pi*c.G*focus I Y
  let m := 2*Real.pi/c.hbar*modular I Y
  let q := (4*Gm*c.hbar)⁻¹ * (modular I Y/focus I Y)
  AreaSource.Sourced w I S Y B.test ∧
  ContDiffAt ℝ 2 (loss e I (B.test Y) (B.bundle Y)) 0 ∧
  iteratedDeriv 2 (loss e I (B.test Y) (B.bundle Y)) 0 / 2 = a ∧
  ∃ (s : ℝ → ℝ → ℝ) (d : ℝ → ℝ) (C : ℝ), 0 < C ∧
    AreaSource.Remainder (loss e I (B.test Y) (B.bundle Y)) a C ∧
    (∀ L > (0:ℝ), hiddenLetter w B S Y L (s L) (d L) ∧
      HasDerivWithinAt (s L) (d L) (Set.Ici 0) 0) ∧
    (∀ᶠ L in atTop, |B.areaLoss Y L - a| ≤ C/L ∧
      ∀ σ, displaced w B L Y σ → MeanBound σ x.D.energy (C/L)) ∧
    Tendsto (fun L => d L / B.areaLoss Y L) atTop (𝓝 q) ∧
    ∀ a₀ > (0:ℝ),
      (∀ j : ℕ, ∃ D > (0:ℝ), ∀ᶠ L in atTop, ∀ p ∈ Set.Ioc 0 (L^(-a₀)),
        |s L p / p - m| ≤ D * (1+Real.log L)^(-(j:ℤ))) ∧
      ∀ ε > (0:ℝ), ∀ᶠ L in atTop, ∀ p ∈ Set.Ioc 0 (L^(-a₀)),
        |s L p / (p*B.areaLoss Y L) - q| < ε

/-- Exhaust the physical frames at each fixed positive dilation, with
no restriction to a thin layer or to priors selected after dilation. -/
def FixedMenus : Prop :=
  ∀ n (Y : Fin n → Profile) S, (∀ i, chosen S (Y i) ∧ smoothList (Y i) I.range) →
    ∀ L > (0:ℝ), ∀ p : Fin n → ℝ, (∀ i, 0 ≤ p i) → (∑ i, p i) ≤ 1 →
      ∃ (entry : Option (Fin n) → State x.H) (ρ : State x.H) (s k : ℝ),
        (∀ A, (entry none).read A = ev x.o A) ∧
        (∀ i, displaced w B L (Y i) (entry (some i))) ∧
        (∀ A, ρ.read A = ∑ i, AreaSource.menuWeight p i * (entry i).read A) ∧
        (∃ F, physicalFrames w B S L F) ∧
        ∀ F, physicalFrames w B S L F → AreaSource.MenuFrames F entry ρ p s k

def MenuBound (Gm : ℝ) :=
  ∀ ε > (0:ℝ), ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ n (Y : Fin n → Profile) S,
    (∀ j, chosen S (Y j) ∧ B.Admitted (Y j) ∧
      smoothList (Y j) (Set.Ioo (I.B-h) I.B)) →
    ∀ᶠ L in atTop, ∀ p : Fin n → ℝ, (∀ i, 0 ≤ p i) → (∑ i, p i) ≤ 1 →
      let D := ∑ i, p i * B.areaLoss (Y i) L
      0 < D → ∃ ρ : State x.H, ∃ s k,
        (∀ A, ρ.read A = (1 - ∑ i, p i : ℝ) * ev x.o A +
          ∑ i, p i * ev (intervalRead w B L (Y i) x.o) A) ∧
        areaRead w B S L ρ s k ∧ s ≤ ((4*Gm*c.hbar)⁻¹+ε)*D

def SharpSlope (Gm : ℝ) :=
  FixedMenus w B ∧ MenuBound w B Gm ∧ ∀ M > (0:ℝ),
    (∀ᶠ h in 𝓝[>] (0:ℝ), ∃ Y, layer I h M Y ∧ B.Admitted Y ∧ FlatCone.monopole Y) ∧
    ∀ ε > (0:ℝ), ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ Y, layer I h M Y → B.Admitted Y →
      ∀ S, chosen S Y → ∀ a > (0:ℝ), ∀ᶠ L in atTop,
        ∃ s d, hiddenLetter w B S Y L s d ∧
          ∀ p ∈ Set.Ioc 0 (L^(-a)), |s p / p - 2*Real.pi*M/c.hbar| < ε ∧
            |B.areaLoss Y L - 8*Real.pi*Gm*M| < ε ∧
            |s p / (p*B.areaLoss Y L) - (4*Gm*c.hbar)⁻¹| < ε

end Null

open Null in
def AreaSlope (w : Field x) (e : Background x) (Gm : ℝ) :=
  MeasuredG w Gm ∧ ∃ H : Harmonics, ∀ I, ∃ B : FlatInverse e H I,
    SharpSlope w B Gm ∧ ∀ Y, smoothList Y I.range → Y ≠ 0 → 0 < focus I Y ∧
      B.Admitted Y → ∀ S, chosen S Y → RarePrior w B S Y Gm

end AreaSlope

section NullFace
namespace Null
open QG.ScalarModel.Null
variable {c : Constants} {x : Realized c} {e : Background x}

structure Diamond (e : Background x) (b : ℝ) (z : Label) where
  future : ℝ
  past : ℝ
  B : ℝ
  rim : ℝ
  slab : Set ℝ
  regular : IsOpen slab ∧ Set.Icc past future ⊆ slab ∧ past < 0 ∧ 0 < future ∧
    0 < b ∧ 0 < rim ∧ 0 < B ∧ ∀ t ∈ slab, Regular e [(z,t)]
  domain : Set Four
  diamond : domain = _root_.interior {p |
    Reaches (waitMetric e [(z,0)] 0) slab (past,0) p ∧
    Reaches (waitMetric e [(z,0)] 0) slab p (future,0)}
  q : QuotientPoint → QuotientPoint
  k : QuotientPoint → ℝ
  V : QuotientPoint → ℝ
  φ : QuotientPoint → ℝ
  affine : ℝ → ℝ
  ends : affine 0 = 0 ∧ affine rim = B ∧ q (0,0) = (future,0) ∧ q (0,rim) = (0,b)
  outward : ∀ n, ‖n‖ = 1 → (0,b • n) ∈ frontier domain
  patch : Set QuotientPoint
  chart : IsOpen patch ∧ Set.MapsTo (fun r => (0,r)) (Set.Ioc 0 rim) patch ∧
    (∀ m : ℕ, ContDiffOn ℝ m q patch ∧ ContDiffOn ℝ m k patch ∧ ContDiffOn ℝ m φ patch) ∧
    ∀ a ∈ patch, 0 < k a ∧ 0 < a.2 ∧ deriv (fun r => V (a.1,r)) a.2 = k a ∧
      (a.1 = 0 → HasDerivAt affine (k a) a.2) ∧ ∀ n : Space3, ‖n‖ = 1 →
        let p := radialMap q a n
        let X := polarFrame q a n
        waitScalar e [(z,0)] 0 p = φ a ∧
        ∀ v w u l, metricPair (waitMetric e [(z,0)] 0 p) (X v u) (X w l) =
          -k a * (V a/a.2*v.1*w.1 + v.1*w.2 + v.2*w.1) +
            a.2^2 * (⟪u,l⟫_ℝ - ⟪n,u⟫_ℝ * ⟪n,l⟫_ℝ)
  upper : UpperCone (waitMetric e [(z,0)] 0) slab b past future rim q k V φ patch
  affineClock : ContinuousOn affine (Set.Icc 0 rim) ∧ StrictMonoOn affine (Set.Icc 0 rim) ∧
    Tendsto (fun r => k (0,r)) (𝓝[>] 0) (𝓝 1)

variable {b : ℝ} {z : Label} (D : Diamond e b z)
def Diamond.g (_ : Diamond e b z) : Metric4 := waitMetric e [(z,0)] 0
def Diamond.field (_ : Diamond e b z) : Function4 := waitScalar e [(z,0)] 0

def tangentMix (h : Metric4) (a : QuotientPoint) (n : Space3) (v : QuotientPoint) (i : Axis) :=
  metricPair (h (radialMap D.q a n)) (polarFrame D.q a n v 0) (polarFrame D.q a n 0 (axis i))
def tangentBlock (h : Metric4) (a : QuotientPoint) (n : Space3) : Mat3 :=
  Matrix.of fun i j => metricPair (h (radialMap D.q a n))
    (polarFrame D.q a n 0 (axis i)) (polarFrame D.q a n 0 (axis j))

def Bondi (h : Metric4) : Prop :=
  ∀ a ∈ D.patch, ∀ n : Space3, ‖n‖ = 1 →
    let t := polarFrame D.q a n (0,1) 0
    metricPair (h (radialMap D.q a n)) t t = 0 ∧
    (∀ i, tangentMix D h a n (0,1) i = 0) ∧ (tangentBlock D h a n).trace = 0

def oddK (H : Harmonics) (h : Metric4) (j : ModeIndex) (v a : QuotientPoint) :=
  let Y := H.atMode j
  let h₂ := fun y => (∫ n : Angle, dot3 (tangentBlock D h y n.val)
    (oddHarmonic Y n.val) ∂solid) / (2*angular j*(angular j-2))
  (∫ n : Angle, ∑ i, tangentMix D h a n.val v i * oddCurl Y n.val i ∂solid) / angular j -
    a.2^2 * fderiv ℝ (fun y => h₂ y / y.2^2) a v

def oddProfile (H : Harmonics) (h : Metric4) (j : ModeIndex) (r : ℝ) :=
  let k := fun v a => oddK D H h j v a / a.2^2
  r^3 * Real.sqrt (angular j/(angular j-2)) / Real.sqrt (c.gamma*c.hbar) *
    (deriv (fun y => k (1,0) (0,y)) r - deriv (fun u => k (0,1) (u,r)) 0) / D.k (0,r)

def φr (r : ℝ) := deriv (fun s => D.φ (0,s)) r
def φu (r : ℝ) := deriv (fun u => D.φ (u,r)) 0
def polarC (a r : ℝ) : Duo := ![polarA c a*r, a*r^2*φr D r/2]
def polarG (r : ℝ) : Duo := ![0,r*φu D r]
def polarW (a r : ℝ) :=
  let V := D.V (0,r)
  a/c.gamma*((a+1)*r*D.k (0,r)-3*V) + a/4 * V*r^2*(φr D r)^2

def polarM (a r : ℝ) : Block2 :=
  let u := polarC D a r
  let g := polarG D r
  let W := polarW D a r
  !![dot2 u u, W; 2*dot2 u g-W, dot2 g g]
def polarB (a r : ℝ) : Block2 := Matrix.of fun i => ![polarC D a r i,polarG D r i]
def polarJ (r : ℝ) : Block2 := !![0,D.k (0,r)/r^2; 0,0]

def rawEven (H : Harmonics) (h : Source) (j : ModeIndex) (r : ℝ) : Duo :=
  let a := angular j
  let xₛ := (∫ n : Angle, dot3 (tangentBlock D h.1 (0,r) n.val)
    (sphereHess (H.atMode j) n.val) ∂solid) / (r^2*a*(a-2))
  ![polarA c a*r*xₛ, r*readScalar H j (fun n => h.2 (radialMap D.q (0,r) n))]

def polarProfile (H : Harmonics) (h : Source) (j : ModeIndex) (F : ℝ → ℝ) :=
  let a := angular j
  let Y := rawEven D H h j
  ∃ N : ℝ → Duo, N 0 = 0 ∧ ContinuousWithinAt N (Set.Ici 0) 0 ∧
    ∀ r ∈ Set.Ioc 0 D.rim,
      HasDerivAt N ((2:ℝ) • (polarB D a r).transpose.mulVec (deriv Y r) -
        (polarJ D r).transpose.mulVec (N r)) r ∧
      F (D.affine r) = (Y r - (polarB D a r).mulVec (((polarM D a r)⁻¹).mulVec (N r)))
        (if j.type = .polar then 0 else 1) / Real.sqrt c.hbar

def c₁ (r : ℝ) := r^2 * φr D r
def lowW (r : ℝ) := polarW D 2 r - c₁ D r * r * φu D r

def Strict (B : ℝ) (positive : Bool) : Prop :=
  1 ≤ B ∧ ∀ r ∈ Set.Ioc 0 D.rim,
    (positive → B⁻¹ ≤ |φu D r| ∧ B⁻¹ ≤ |φr D r| ∧ B⁻¹ ≤ |lowW D r/r^5|) ∧
    ∀ j : ModeIndex, 2 ≤ j.degree →
      let A := polarA c (angular j)
      let d := (polarM D (angular j) r).det
      A^4*r^2/B ≤ d ∧ d ≤ B*A^4*r^2

def evenData (H : Harmonics) (positive : Bool) (v : Source) (F : Profile) :=
  ∀ j : ModeIndex, j.type ≠ .odd →
      if 2 ≤ j.degree then polarProfile D H v j (F j)
      else
        let y := fun r => rawEven D H v j r 1 / Real.sqrt c.hbar
        let y' := if ¬positive then y else if j.degree = 0 then
          Dlow (fun r => r * φu D r) y
        else Dlow (fun r => -lowW D r / c₁ D r) (Dlow (c₁ D) y)
        ∀ r ∈ Set.Ioc 0 D.rim, F j (D.affine r) = y' r

def NullData (H : Harmonics) (positive : Bool) (h : Source) (F : Profile) :=
  (∀ j : ModeIndex, j.type = .odd → ∀ r ∈ Set.Ioc 0 D.rim,
    F j (D.affine r) = oddProfile D H h.1 j r) ∧
  ∃ ξ : Four → Four,
    let v := movePoints D.g D.field h ξ
    polarGauge D.q D.patch ξ v ∧ Bondi D v.1 ∧ evenData D H positive v F

end Null

end NullFace

section FaceInverse
namespace Null
open QG.ScalarModel.Null
variable {c : Constants} {x : Realized c} {e : Background x}
variable {b : ℝ} {z : Label} {D : Diamond e b z}

def completeIn (D : Diamond e b z) (J : Source) :=
  CompleteSource D.g D.field D.slab J ∧ locus J ⊆ D.domain

def sourceZero (D : Diamond e b z) (J : Source) :=
  ∃ v : Source, MetricSource v.1 ∧ HasCompactSupport v.2 ∧
    (∀ n : ℕ, ContDiff ℝ n v.2) ∧ locus v ⊆ D.domain ∧
    ∀ p ∈ D.domain,
      HasDerivAt (fun t : ℝ => fieldEq c (D.g + t • v.1) (D.field + t • v.2) p)
        (J.1 p,J.2 p) 0

def initialDual (D : Diamond e b z) (J : Source) (f : Amp) :=
  ∀ v : Label, let t := fun a : ℝ => e.flow (energyData c (z + a • v))
               let h := fun p => deriv (fun a => metricPath c e.lift (t a) p) 0
               let φ := fun p => deriv (fun a => scalarPath (t a) p) 0
               sourcePair D.g J (h,φ) = 2*c.hbar*(pairAmp (amplitude c.hbar v) f).im

structure Inverse (H : Harmonics) (D : Diamond e b z) (positive : Bool) (C : ℝ) where
  strict : Strict D C positive
  read : Source → Profile
  f : Profile → Amp
  trace : ∀ J, completeIn D J → energyDomain positive D.B (read J) ∧
    (∃ R A, Green c D.g D.field D.slab J R true ∧ Green c D.g D.field D.slab J A false ∧
      NullData D H positive (A-R) (read J) ∧
      (halfSq (read J) = 0 → pureGauge D.g D.field D.domain b (A-R))) ∧ initialDual D J (f (read J))
  kernel : ∀ J, completeIn D J → (halfSq (read J) = 0 ↔ sourceZero D J)
  dense : ∀ F, energyDomain positive D.B F → ∀ ε > (0:ℝ),
    ∃ J, completeIn D J ∧ energyForm positive D.B (read J-F) < ENNReal.ofReal ε
  realLinear : ∀ F G, completed D.B F → completed D.B G → ∀ a : ℝ,
    f (a • F + G) =ᵐ[volume] a • f F + f G
  norm : ∀ F, completed D.B F → Amplitude (f F) ∧
    halfNorm F / C ≤ normAmp (f F) ∧ normAmp (f F) ≤ C*halfNorm F
  energy : ∀ F, energyDomain positive D.B F →
    let h := weightedAmp (f F) (fun k => Real.sqrt (b*‖k‖))
    let d := b*(energyForm positive D.B F).toReal
    Amplitude h ∧ d/C ≤ normAmp h ^ 2 ∧ normAmp h ^ 2 ≤ C*d
  form : ∀ F G, energyDomain positive D.B F → energyDomain positive D.B G →
    2*c.hbar*(pairAmp (f F) (f G)).im = c.hbar*faceSigma D.B F G

def angularRead (H : Harmonics) (D : Diamond e b z) (a : Species → Function4) : Profile :=
  fun j t =>
    let r := Function.invFunOn D.affine (Set.Icc 0 D.rim) t
    let n := angular j
    let d := n*(n-2)
    let p := d^2 * (polarM D n r).det^2
    if j.degree < 2 then 0 else
      readScalar H j (fun v => a j.type (t,v)) *
        match j.type with
        | .odd => Real.sqrt d
        | .polar => polarA c n * p
        | .scalar => p

def patch (H : Harmonics) (D : Diamond e b z) (I : Set ℝ) (O : Disk) : Set Profile :=
  {F | completed D.B F ∧ ∀ ε > (0:ℝ), ∃ a,
    supportedPotential I O a ∧ halfSq (angularRead H D a - F) < ENNReal.ofReal ε}

variable {H : Harmonics} {positive : Bool} {C : ℝ}
variable (w : Field x) (J : Inverse H D positive C)

def native (L : ℝ) (F : Profile) :=
  comoving x L (pullOp x.J (unitaryOp (w.W (dilate L (J.f F)))))

def observed (S : History → Tangent) (L t : ℝ) (F : Profile) :=
  unitaryOp (w.W (dilate L ((S [(z,t)]).direct (J.f F))))

def nativeAlgebra (L : ℝ) (A : Set Profile) : Algebra x.H := generated (native w J L '' A)
def whole (L : ℝ) := nativeAlgebra w J L {F | completed D.B F}
def atMark (S : History → Tangent) (L t : ℝ) (A : Set Profile) : Algebra x.H :=
  generated (observed w J S L t '' A)

def Promise (L W : ℝ) : Set (State x.H) :=
  {ρ | MeanBound ρ x.F.energy (c.hbar*W/b) ∧
    ∀ A ∈ commutant (whole w J L), ρ.read A = ev x.o A}

def Equivalence (S : History → Tangent) :=
  ∀ A, realClosed D.B A → ∀ W > (0:ℝ), ∀ K, IsCompact K → K ⊆ D.slab →
    ∃ B > (0:ℝ), ∀ ε > (0:ℝ), ∀ᶠ L in atTop, ∀ t ∈ K,
      let U := waitMap x (L*t)
      let Φ := pullOp (entrance w z L) ∘ U
      let M := nativeAlgebra w J L A
      let N := atMark w J S L t A
      let P := Promise w J L W
      Simulates M N P (identityOp x.H) Φ ε ∧ Simulates N M P Φ (identityOp x.H) ε ∧
      (∀ ρ ∈ P, ∃ σ, Reduced Φ ρ σ ∧ MeanBound σ x.D.energy (B*(L+c.hbar*W/(L*b)))) ∧
      (positive → ∃ σ, VacuumRestriction x Φ σ ∧ L/B ≤ stateMean σ x.D.energy)

def PatchCommutation (S : History → Tangent) :=
  ∀ I : Set ℝ, IsOpen I → closure I ⊆ Set.Ioo 0 D.B → ∀ O O' : Disk,
    Disjoint O.region O'.region → ∀ t ∈ D.slab, ∀ L > 0,
    commutes (atMark w J S L t (patch H D I O)) (atMark w J S L t (patch H D I O'))

end Null

end FaceInverse

end QG.Canonical
