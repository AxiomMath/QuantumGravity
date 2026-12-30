import QG.ScalarModel.BlackHoles.Radial

/-! Volume IV · Backward amplitudes, forward scattering, positive band profiles and
luminosity. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal ComplexOrder ComplexConjugate
namespace QG.ScalarModel

open scoped Classical Matrix.Norms.Frobenius
open Null
namespace BH
variable {c : Constants} {x : Realized c} {w : Field x}

abbrev Wave := ℝ → ℂ
def tortoise (r : ℝ) := r + 2*Real.log (r/2-1)
def radialV (s : Species) (l : ℕ) (r : ℝ) :=
  let b := 1-2/r
  let a := (l:ℝ)*(l+1)
  let μ := (a-2)/2
  match s with
  | .scalar => b*(a/r^2+2/r^3)
  | .odd => b*(a/r^2-6/r^3)
  | .polar => 2*b*(μ^2*(μ+1)*r^3+3*μ^2*r^2+9*μ*r+9)/(r^3*(μ*r+3)^2)

def asymptote (f : Wave) (z : ℝ) (D : Filter ℝ) (a b : ℂ) :=
  let h := fun u => f u - a*cis (z*u) - b*cis (-z*u)
  Tendsto h D (𝓝 0) ∧ Tendsto (deriv h) D (𝓝 0)

structure Jost (s : Species) (l : ℕ) (z : ℝ) where
  χ : Wave
  A : ℂ
  B : ℂ
  equation : ContDiff ℝ 2 χ ∧ ∀ r > (2:ℝ),
    let u := tortoise r
    (-iteratedDeriv 2 χ u) + radialV s l r * χ u = (z:ℂ)^2 * χ u
  inWave : asymptote χ z atBot 1 0
  outWave : asymptote χ z atTop A B
  flux : ‖A‖^2-‖B‖^2 = 1

def validMode (s : Species) (l : ℕ) := s ≠ .scalar → 2 ≤ l
def twist (l : ℕ) (z : ℝ) : ℂ :=
  let μ := ((l:ℝ)*(l+1)-2)/2
  let d := μ*(μ+1)/3
  (d-Complex.I*z)/(d+Complex.I*z)

structure Barrier where
  A : Species → ℕ → Wave
  B : Species → ℕ → Wave
  solutions : ∀ s l, validMode s l → ∀ z > 0, ∃ f : Jost s l z, A s l z = f.A ∧ B s l z = f.B
  even : ∀ l ≥ 2, ∀ z > 0, A .polar l z = A .odd l z ∧ B .polar l z = B .odd l z * twist l z
  smooth : ∀ s l, validMode s l → ∀ j : ℕ, ContDiffOn ℝ j (A s l) (Set.Ioi 0) ∧
    ContDiffOn ℝ j (B s l) (Set.Ioi 0)

variable (F : Barrier)
def trans (i : ModeIndex) (z : ℝ) := (F.A i.type i.degree z)⁻¹
def reflectOut (i : ModeIndex) (z : ℝ) := F.B i.type i.degree z * trans F i z
def reflectIn (i : ModeIndex) (z : ℝ) := -conj (F.B i.type i.degree z) * trans F i z
def scattering (i : ModeIndex) (z : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![conj (reflectIn F i z), conj (trans F i z); conj (trans F i z), conj (reflectOut F i z)]
def Γ (s : Species) (l : ℕ) (z : ℝ) := ‖(F.A s l z)⁻¹‖^2

def thermal (z : ℝ) := (Real.exp (8*Real.pi*z)-1)⁻¹
def boson (r : ℝ) := (1+r)*Real.log (1+r) - r*Real.log r
def occupation (i : ModeIndex) (z : ℝ) := Γ F i.type i.degree z * thermal z
def temperature (c : Constants) (M : ℝ) := c.hbar/(8*Real.pi*c.G*M)

def start (s : Species) : ℕ := if s = .scalar then 0 else 2
def integrated (h : ModeIndex → ℝ → ℝ) : ℝ≥0∞ :=
  ∑' i, ∫⁻ z in Set.Ioi (0:ℝ), ENNReal.ofReal (h i z / (2*Real.pi))
def alpha (F : Barrier) := (integrated fun i z => z*occupation F i z).toReal
def powerBound :=
  integrated (fun i z => z*occupation F i z) < ⊤ ∧
    7.8223609299e-5 < alpha F ∧ alpha F < 7.8223609407e-5

def waveGram (f g : Wave) := ∫ k in Set.Ioi (0:ℝ), conj (f k) * g k
def positiveBand (f : Wave) :=
  (∀ j : ℕ, ContDiff ℝ j f) ∧ HasCompactSupport f ∧ tsupport f ⊆ Set.Ioi 0
def localized (f : Wave) (I : Null.Band) := positiveBand f ∧ tsupport f ⊆ I.range
def unitWave (f : Wave) := positiveBand f ∧ waveGram f f = 1

def monopole : ModeIndex := ⟨.scalar,0,0,fun h => False.elim (h rfl)⟩

theorem bothSpins (l : ℕ) (h : 2 ≤ l) (z : ℝ) (hz : 0 < z) :
    Γ F .polar l z = Γ F .odd l z := by
  unfold Γ
  rw [(F.even l h z hz).1]

end BH
end QG.ScalarModel
