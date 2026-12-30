import QG.Canonical.BlackHoles.BindingRanges
import QG.Canonical.BlackHoles.BodyPlacement
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Measure.WithDensity

/-! Volume V. Fix the hard disintegration in physical momentum and write the complementary
coordinates without the travelling variables. -/

noncomputable section
open MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Canonical.ReserveFibre
open ScalarModel ScalarModel.BH ScalarModel.Null

abbrev Occupation := Σ n : ℕ, Shell n × Spins n

def occupationMeasure : Measure Occupation :=
  Measure.sum fun n => Measure.map (Sigma.mk n)
    ((volume : Measure (Shell n)).prod (Measure.count : Measure (Spins n)))

/-- Disintegrate the physical Lebesgue measure in hard energy and momentum.
The graph law fixes the density in the complementary coordinates. -/
structure HardMeasure (c : Constants) (h : ℕ) where
  atTotals : ℝ × Space3 → Measure (Shell h)
  measurable : Measurable atTotals
  totals : ∀ z, ∀ᵐ k ∂atTotals z, Body.energy c k = z.1 ∧ Body.momentum c k = z.2
  disintegration :
    Measure.map (fun k : Shell h => ((Body.energy c k, Body.momentum c k), k)) volume =
      (volume : Measure (ℝ × Space3)).bind
        (fun z => Measure.map (fun k => (z, k)) (atTotals z))

  /-- Pull fixed product coordinates back to physical Lebesgue fibres.
  The factor depends only on the hard tuple. Its square transports every
  eligible hard fibre to the same probability law of centred shapes. -/
  reference : Measure (Shell h)
  normalized : reference Set.univ = 1
  halfDensity : Shell h → ℝ
  measurableDensity : Measurable halfDensity
  nonnegative : ∀ k, 0 ≤ halfDensity k
  permute : ∀ (e : Equiv.Perm (Fin h)) k, halfDensity (k ∘ e) = halfDensity k
  rotate : ∀ (g : Space3 ≃ₗᵢ[ℝ] Space3) k, halfDensity (g ∘ k) = halfDensity k
  patch : ∀ k, 0 < halfDensity k → ∀ i,
    frequency c (k i) / Body.energy c k ∈ Set.Ioo (1/10 : ℝ) (15/100)
  fixedShape : ∀ d p, ‖p‖ < d/100 →
    Measure.map BindingRanges.shape ((atTotals (d, p)).withDensity
      (fun k => ENNReal.ofReal (halfDensity k ^ 2))) = reference

def HardMeasure.recoiling {c : Constants} {h : ℕ} (D : HardMeasure c h)
    (d : ℝ) (P : Space3) : Measure (Shell h × Occupation) :=
  occupationMeasure.bind fun q =>
    Measure.map (·, q) (D.atTotals (d, P - Body.momentum c q.2.1))

/-- Convert a separately symmetric block coefficient into the normalization
of the fully symmetric sector. The disintegration uses physical momenta. -/
def symmetrization (n h l : ℕ) : ℝ :=
  Real.sqrt (((n+(h+l)).factorial : ℝ) /
    ((n.factorial : ℝ) * h.factorial * l.factorial))

abbrev SpinMatrix := Matrix (Fin 2) (Fin 2) ℂ

def pauliMomentum (k : Space3) : SpinMatrix :=
  !![(k 2 : ℂ), (k 0 : ℂ) - Complex.I * (k 1 : ℂ);
    (k 0 : ℂ) + Complex.I * (k 1 : ℂ), -(k 2 : ℂ)]

/-- The lift relates the spin column to the rotation of actual momenta. -/
structure Rotation where
  spin : SpinMatrix
  unitary : spin.conjTranspose * spin = 1
  determinant : spin.det = 1
  momentum : Space3 ≃ₗᵢ[ℝ] Space3
  covers : ∀ k, pauliMomentum (momentum k) = spin * pauliMomentum k * spin.conjTranspose

/-- Matrix coefficients of the even symmetric power in the normalized
magnetic basis, indexed from minus the integer spin. -/
def spinEntry (g : Rotation) (J m n : ℕ) : ℂ :=
  let magnetic := fun j => (Finset.univ : Finset (Fin (2*J) → Fin 2)).filter
    (fun u => (Finset.univ.filter fun i => u i = 0).card = j)
  (∑ a ∈ magnetic m, ∑ b ∈ magnetic n, ∏ i, g.spin (a i) (b i)) /
    Real.sqrt (((magnetic m).card : ℝ) * (magnetic n).card)

end QG.Canonical.ReserveFibre
