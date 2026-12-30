import QG.ScalarModel.BlackHoles.Barriers
import QG.ScalarModel.BlackHoles.RegularCollapse

/-! Volume IV · Switched packet, TT projection in Cartesian slots, physical shear
normalization and reflected orientation. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal ComplexOrder ComplexConjugate
namespace QG.ScalarModel

open scoped Classical Matrix.Norms.Frobenius
open Null
namespace BH
variable {c : Constants} {x : Realized c} {w : Field x}
variable {P : Shape} {δ : ℝ} {g : Geometry P δ}

structure Windowed where
  χ : ℝ → ℝ
  smooth : ∀ j : ℕ, ContDiff ℝ j χ
  inside : (∀ t, |t| ≤ 1/2 → χ t = 1) ∧ tsupport χ ⊆ Set.Ioo (-1) 1
  order : ℕ
  gravity : 24 ≤ order

def switched (d : Windowed) (W : ℝ) (s : Species) (f : Wave) : Wave :=
  let j := if s = .scalar then 20 else d.order
  let u := fun y => ∫ k in Set.Ioi (0:ℝ), cis (-k*y) * f k *
    (-Complex.I*k)^(-(j:ℤ)) / Real.sqrt (4*Real.pi*k)
  iteratedDeriv j (fun y => d.χ (y/W) * u y)

def realPart (p : Wave) (momentum : Bool) :=
  fun t => Real.sqrt 2 * (if momentum then -(p t).im else (p t).re)

abbrev Coeff := ℝ × ℝ × ℝ × ℝ

def oddCoefficient (D : Surface g) (j : ModeIndex) (P : ℝ → ℝ) (mom : Bool) (ρ : ℝ) : Coeff :=
  let d := angular j-2
  let C := polarA units (angular j)
  let γ := units.gamma
  let r := fun t => (D.vr t).2
  let a := r ρ/ρ
  let Z := (D.n ρ).2/(γ*r ρ*a)
  let F := fun t => -d/C*t*∫ u in (0:ℝ)..t, P u
  let h := fun t => r t*P t
  if mom then Real.sqrt (2*γ) • ((0:ℝ),d*h ρ/(2*C*γ*(r ρ)^2)+2*Z*F ρ/ρ^2,(0:ℝ),
    deriv h ρ/(C*γ*a^2)-2*Z*deriv F ρ/d)
  else (Real.sqrt (2*γ))⁻¹ • ((0:ℝ),F ρ/ρ^2,(0:ℝ),2*deriv F ρ/d)

def evenCoefficient (j : ModeIndex) (P : ℝ → ℝ) (mom : Bool) (ρ : ℝ) : Coeff :=
  let a := angular j
  let S := fun t => units.gamma*polarA units a * ∫ s in (0:ℝ)..t, (t-s)*P s
  let u := if mom then -deriv S else S
  let D₀ := u ρ/ρ^3
  let D₁ := fun t => deriv u t/(a*t)
  (Real.sqrt (2*units.gamma))⁻¹ •
    (D₀,D₁ ρ,-D₀/2,(2*deriv D₁ ρ+4*D₁ ρ/ρ-D₀)/(a-2))

def angularTensor (H : Harmonics) (j : ModeIndex) (x : Space3) (d : Coeff) :=
  let r := ‖x‖
  let n := r⁻¹ • x
  let Y := H.atMode j
  let X := if j.type = .odd then oddCurl Y n else sphereGradient Y n
  let T := if j.type = .odd then (1/(2*r^2)) • oddHarmonic Y n else sphereHess Y n
  Matrix.of fun i l => d.1 * Y n * n i * n l +
    d.2.1/r * (n i*X l + X i*n l) +
    d.2.2.1 * Y n * Project n i l + d.2.2.2*T i l

def ttTransform (H : Metric3) (k : Space3) (i j : Axis) : ℂ :=
  let A := fun l m => transform (fun r => H r l m) k
  let u := TTproject k (Matrix.of fun l m => (A l m).re)
  let v := TTproject k (Matrix.of fun l m => (A l m).im)
  u i j + Complex.I*v i j

def coefficients (D : Surface g) (H : Harmonics) (j : ModeIndex) (p : ℝ → ℝ)
    (ρd : ℝ) (mom : Bool) (k : Space3) : Fibre :=
  let Y := H.atMode j
  let P := fun r => p (ρd-r)
  let m := fun r => if mom then deriv p (ρd-r) else P r
  let h := fun x : Space3 => angularTensor H j x
    (if j.type = .odd then oddCoefficient D j P mom ‖x‖ else evenCoefficient j P mom ‖x‖)
  if j.type = .scalar then
    Sum.elim (fun _ => 0) (fun _ => transform (fun x => m ‖x‖ * Y (‖x‖⁻¹ • x) / ‖x‖) k)
  else Sum.elim (fun i => ttTransform h k i.1 i.2) (fun _ => 0)

def rawAxis (D : Surface g) (H : Harmonics) (d : Windowed) (W Rd : ℝ)
    (j : ModeIndex) (f : Wave) (p : Bool) : Amp :=
  let h := realPart (switched d W j.type f) p
  let u := coefficients D H j h (Rd-1)
  fun k i => (‖k‖ * u false k i + Complex.I*u true k i)/Real.sqrt (2*‖k‖)

def calibrates {ι : Type} [Fintype ι] (T : OscFrame w ι) (L ε : ℝ) (axis : ι → Bool → Amp) :=
  ∃ C : ι → Bool → ι → Bool → ℝ,
    (∀ i p j q, |C i p j q - (if i = j ∧ p = q then 1 else 0)| ≤ ε) ∧
    ∀ i p, let u := ∑ j, ∑ q, C i p j q • axis j q
           Amplitude (axis i p) ∧ (if p then T.p i else T.q i) =ᵐ[volume] dilate L u

end BH
end QG.ScalarModel
