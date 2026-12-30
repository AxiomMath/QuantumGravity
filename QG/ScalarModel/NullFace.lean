import QG.ScalarModel.AreaSlope

/-! Exposition, `def:face`. Bondi chart of the upper cone, angular projection and fixed-tip
gauge corrections. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal ComplexOrder ComplexConjugate
namespace QG.ScalarModel

open scoped Matrix.Norms.Frobenius Classical
namespace Null
variable {c : Constants} {x : Realized c} {e : Background x}

abbrev Param := ℝ × ℝ
abbrev QuotientPoint := ℝ × ℝ
abbrev Duo := Fin 2 → ℝ
abbrev Block2 := Matrix (Fin 2) (Fin 2) ℝ

def Completion (χ : Test) : Prop :=
  radialTest χ ∧ ∀ᶠ r in 𝓝 (0 : Space3), χ r = 1

def Seed (c : Constants) (χ : Test) (θ : Param) (z : Label) :=
  z.1 = 0 ∧ z.2.1 = 0 ∧ ∀ y, z.2.2 y =
    Real.sqrt (θ.1 / (Real.pi*c.G)) * (1-θ.2*‖y‖^2) * χ y

def lie (g : Metric4) (ξ : Four → Four) (p : Four) : Tensor :=
  Matrix.of fun i j => ∑ k, (at4 (ξ p) k * d4 (fun z => g z i j) k p +
    g p k j * d4 (fun z => at4 (ξ z) k) i p + g p i k * d4 (fun z => at4 (ξ z) k) j p)

def movePoints (g : Metric4) (φ : Function4) (h : Source) (ξ : Four → Four) : Source :=
  (h.1 + lie g ξ, fun p => h.2 p + fderiv ℝ φ p (ξ p))

def radialMap (q : QuotientPoint → QuotientPoint) (a : QuotientPoint) (n : Space3) : Four :=
  ((q a).1, (q a).2 • n)

def polarFrame (q : QuotientPoint → QuotientPoint) (a : QuotientPoint) (n : Space3)
    (v : QuotientPoint) (u : Space3) :=
  fderiv ℝ (fun b => radialMap q b n) a v + (0,(q a).2 • (u - ⟪n,u⟫_ℝ • n))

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

def oddCurl (Y : Function3) (n : Space3) : Space3 :=
  WithLp.toLp 2 ((-crossMatrix n).mulVec (sphereGradient Y n))

def oddHarmonic (Y : Function3) (n : Space3) : Mat3 :=
  let E := -crossMatrix n * sphereHess Y n
  E + E.transpose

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

def polarA (c : Constants) (a : ℝ) := Real.sqrt (a*(a-2)/c.gamma)
def φr (r : ℝ) := deriv (fun s => D.φ (0,s)) r
def φu (r : ℝ) := deriv (fun u => D.φ (u,r)) 0
def polarC (a r : ℝ) : Duo := ![polarA c a*r, a*r^2*φr D r/2]
def polarG (r : ℝ) : Duo := ![0,r*φu D r]
def polarW (a r : ℝ) :=
  let V := D.V (0,r)
  a/c.gamma*((a+1)*r*D.k (0,r)-3*V) + a/4 * V*r^2*(φr D r)^2
def dot2 (x y : Duo) := ∑ i, x i * y i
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

def Dlow (f y : ℝ → ℝ) (r : ℝ) := y r - 2/(f r) * ∫ t in (0:ℝ)..r, f t * deriv y t
def c₁ (r : ℝ) := r^2 * φr D r
def lowW (r : ℝ) := polarW D 2 r - c₁ D r * r * φu D r

def Strict (B : ℝ) (positive : Bool) : Prop :=
  1 ≤ B ∧ ∀ r ∈ Set.Ioc 0 D.rim,
    (positive → B⁻¹ ≤ |φu D r| ∧ B⁻¹ ≤ |φr D r| ∧ B⁻¹ ≤ |lowW D r/r^5|) ∧
    ∀ j : ModeIndex, 2 ≤ j.degree →
      let A := polarA c (angular j)
      let d := (polarM D (angular j) r).det
      A^4*r^2/B ≤ d ∧ d ≤ B*A^4*r^2

def NullData (H : Harmonics) (positive : Bool) (h : Source) (F : Profile) :=
  ∃ ξ : Four → Four, (∀ k : ℕ, ContDiffOn ℝ k ξ (Prod.fst ⁻¹' D.slab)) ∧
    let v := movePoints D.g D.field h ξ
    Bondi D v.1 ∧ ∀ j, if j.type = .odd then
        ∀ r ∈ Set.Ioc 0 D.rim, F j (D.affine r) = oddProfile D H v.1 j r
      else if 2 ≤ j.degree then polarProfile D H v j (F j)
      else
        let y := fun r => rawEven D H v j r 1 / Real.sqrt c.hbar
        let y' := if ¬positive then y else if j.degree = 0 then
          Dlow (fun r => r * φu D r) y
        else Dlow (fun r => -lowW D r / c₁ D r) (Dlow (c₁ D) y)
        ∀ r ∈ Set.Ioc 0 D.rim, F j (D.affine r) = y' r

end Null
end QG.ScalarModel
