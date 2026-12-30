import QG.ScalarModel.Packets
import QG.ScalarModel.Entanglement

/-! Volume III · Whole rays, tensor primitive, angular modes, half derivative and energy
forms. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal ComplexOrder ComplexConjugate
namespace QG.ScalarModel

open scoped Classical

namespace Null
inductive Species where
  | scalar | odd | polar
  deriving DecidableEq

structure ModeIndex where
  type : Species
  degree : ℕ
  component : Fin (2*degree+1)
  high : type ≠ .scalar → 2 ≤ degree

abbrev Profile := ModeIndex → ℝ → ℝ

def angular (j : ModeIndex) : ℝ := (j.degree:ℝ)*(j.degree+1)

structure Band where
  center : ℝ
  width : ℝ
  inside : 0 < width ∧ width < center

def Band.A (I : Band) := I.center - I.width
def Band.B (I : Band) := I.center + I.width
def Band.range (I : Band) := Set.Ioo I.A I.B

def tensorT (g : ℝ → ℝ) (x : ℝ) := g x - 2/x * ∫ y in (0:ℝ)..x, g y
def transformShape (Y : Profile) : Profile :=
  fun j => if j.type = .scalar then Y j else tensorT (Y j)
def strain (F : Profile) : Profile :=
  fun j x => if j.type = .scalar then F j x else
    F j x - 2*x * ∫ y in Set.Ioi x, F j y/y^2

def smoothList (Y : Profile) (U : Set ℝ) : Prop :=
  (∃ K, IsCompact K ∧ K ⊆ U ∧ ∀ j, tsupport (Y j) ⊆ K) ∧
  (∀ j (n : ℕ), ContDiff ℝ n (Y j)) ∧
  ∀ n m : ℕ, (∑' j, ∫⁻ x, ENNReal.ofReal (((j.degree:ℝ)+1)^m *
    (iteratedDeriv n (Y j) x)^2)) < ⊤

def transform1 (g : ℝ → ℝ) (ξ : ℝ) : ℂ :=
  limUnder atTop (fun R : ℝ => (∫ x in -R..R, cis (-ξ*x) * g x) / Real.sqrt (2*Real.pi))

def shearGram (F G : Profile) : ℂ :=
  2*∑' j, ∫ ξ in Set.Ioi (0:ℝ), ξ * conj (transform1 (F j) ξ) * transform1 (G j) ξ

def halfSq (F : Profile) : ℝ≥0∞ :=
  ENNReal.ofReal (1/(2*Real.pi)) * ∑' j, ∫⁻ z : ℝ × ℝ,
    ENNReal.ofReal (((F j z.1 - F j z.2)/(z.1-z.2))^2)

def halfNorm (F : Profile) := Real.sqrt (halfSq F).toReal

def completed (B : ℝ) (F : Profile) : Prop :=
  (∀ j, Measurable (F j) ∧ ∀ x, x ∉ Set.Ioo 0 B → F j x = 0) ∧ halfSq F < ⊤ ∧
  ∀ ε > (0 : ℝ), ∃ G, smoothList G (Set.Ioo 0 B) ∧ halfSq (F-G) < ENNReal.ofReal ε

def order (positive : Bool) (j : ModeIndex) :=
  if positive ∧ j.degree = 0 then 1 else if positive ∧ j.degree = 1 then 3 else j.degree

def energyForm (positive : Bool) (B : ℝ) (F : Profile) : ℝ≥0∞ :=
  ∑' j, let n := (order positive j : ℝ)
        ∫⁻ t in Set.Ioo 0 B, ENNReal.ofReal ((deriv (F j) t)^2 + n*(n+1)*(F j t/t)^2)

def energyDomain (positive : Bool) (B : ℝ) (F : Profile) : Prop :=
  completed B F ∧ (∀ j, AbsolutelyContinuousOnInterval (F j) 0 B) ∧ energyForm positive B F < ⊤

def faceSigma (B : ℝ) (F G : Profile) :=
  -(∑' j, ∫ y in (0:ℝ)..B, F j y * deriv (G j) y - deriv (F j) y * G j y)

def focus (I : Band) (Y : Profile) : ℝ :=
  ∑' j, ∫ x in (0:ℝ)..I.B, I.B*(I.B-x)*x * (deriv (fun y => Y j y / y) x)^2
def modular (I : Band) (Y : Profile) : ℝ :=
  ∑' j, ∫ x in I.A..I.B, (x-I.A)*(I.B-x)/(I.B-I.A) * (deriv (Y j) x)^2

def sphereGradient (g : Function3) (n : Space3) : Space3 :=
  WithLp.toLp 2 (fun i => ∑ j, Project n i j * partialD g j n)

def sphereHess (g : Function3) (n : Space3) : Mat3 :=
  TTproject n (Matrix.of fun i j => partialD (partialD g i) j n)

def crossMatrix (n : Space3) : Mat3 :=
  !![0, -n 2, n 1; n 2, 0, -n 0; -n 1, n 0, 0]

structure Harmonics where
  Y : ∀ l : ℕ, Fin (2*l+1) → Function3
  smooth : ∀ l j (m : ℕ), ContDiff ℝ m (Y l j)
  homogeneous : ∀ l j (a : ℝ) p, Y l j (a • p) = a^l * Y l j p
  harmonic : ∀ l j, grad2 (Y l j) = 0
  orthogonal : ∀ l k i j, (∫ n, Y l i n.val * Y k j n.val ∂solid) =
    if l = k ∧ i.val = j.val then 1 else 0

def Harmonics.atMode (B : Harmonics) (j : ModeIndex) := B.Y j.degree j.component

def tensorHarmonic (B : Harmonics) (j : ModeIndex) (n : Space3) :=
  let T := sphereHess (B.atMode j) n
  let a := angular j
  let E := crossMatrix n * T
  Real.sqrt (2/(a*(a-2))) • (if j.type = .polar then T else (2:ℝ)⁻¹ • (E+E.transpose))

def readScalar (B : Harmonics) (j : ModeIndex) (f : Space3 → ℝ) : ℝ :=
  ∫ n : Angle, f n.val * B.atMode j n.val ∂solid
def readTensor (B : Harmonics) (j : ModeIndex) (f : Space3 → Mat3) : ℝ :=
  ∫ n : Angle, dot3 (f n.val) (tensorHarmonic B j n.val) ∂solid

end Null
end QG.ScalarModel
