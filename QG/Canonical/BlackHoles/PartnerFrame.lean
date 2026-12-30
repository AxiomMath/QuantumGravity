import QG.ScalarModel.BlackHoles.Carrier

/-! Volume V · The second angular section is independent of the multiplicity at the walking
level. Use the character basis for spatial parity and scalar sign, in that order. -/

noncomputable section
open MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace
namespace QG.Canonical.PartnerFrame
open ScalarModel ScalarModel.BH ScalarModel.BH.IdleLaw

abbrev Signs := Bool × Bool

def character (a b : Signs) : ℂ :=
  (if a.1 && b.1 then -1 else 1) * (if a.2 && b.2 then -1 else 1)

structure Data (s : ScalarModel.BH.IdleLaw.Setting) (μ : Measure Mat3) where
  n : ℕ
  positive : 0 < n
  basis : Fin n → Mat3 → ℂ
  realBasis : ∀ j g, spinFrame g → conj (basis j g) = basis j g
  angular : ∀ j, basis j ∈ Driven.degree (Jp s)
  orthogonal : ∀ i j, (∫ g, conj (basis i g) * basis j g ∂μ) =
    if i = j then 1 else 0
  complete : ∀ u ∈ Driven.degree (Jp s), ∀ h, spinFrame h →
    u h = ∑ j, (∫ g, conj (basis j g) * u g ∂μ) * basis j h

variable {s : ScalarModel.BH.IdleLaw.Setting} {μ : Measure Mat3} (D : Data s μ)

abbrev Data.Index := Fin D.n × Signs

def Data.rotation (g : Mat3) (j k : D.Index) : ℂ :=
  if j.2 = k.2 then
    ∫ h, conj (D.basis j.1 h) * D.basis k.1 (g.transpose*h) ∂μ
  else 0

def Data.partner (χ : Mat3 → ℝ) (g : Mat3) (a : Signs) (j : D.Index) : ℂ :=
  character j.2 a / 2 * ∫ h, conj (D.basis j.1 h) * χ (g.transpose*h) ∂μ

def Data.section (j : D.Index) (h : Mat3) (b : Signs) : ℂ :=
  D.basis j.1 h * character j.2 b

variable {c : Constants} (x : Realized c)

/-- Inversion of all momenta acts on scalar polarizations without a
spin multiplier. The other sign is parity of the scalar count. -/
def Carries (v : D.Index → x.H.E) : Prop :=
  (∀ j k, ⟪v j, v k⟫_ℂ = if j = k then 1 else 0) ∧
  (∀ j, x.θ.boundary.symmetry.sign (v j) = character j.2 (false,true) • v j) ∧
  (∀ j n, ∀ᵐ k ∂volume, ∀ σ, x.F.wave n (v j) (-k) σ =
    character j.2 (true,false) * x.F.wave n (v j) k σ) ∧
  ∀ (g : Mat3) (A : Lorentz), spinFrame g → A.L (1,0) = (1,0) →
    (∀ u i, (A.L (0,u)).2 i = g.mulVec u i) →
    ∀ j, x.F.boost A (v j) = ∑ k, D.rotation g k j • v k

end QG.Canonical.PartnerFrame
