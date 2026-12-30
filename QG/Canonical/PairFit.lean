import QG.ScalarModel.Scattering

/-! Volumes II and V · The second fit is external to the seven scalar clauses. The bound on
a full energy ball precedes the packet choice. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace Classical
namespace QG.Canonical
open ScalarModel

variable {c : Constants} {y : Realized c}

/-- The measured mass of the whole stationary three-graviton sector.
Fock waves use Lebesgue measure and no additional factorial. -/
def tripleMass (q : Packets y) (a : ℝ) (u : Sector 2) :=
  let Y := y.F.wave 3 (collision y 1 (q.trial a u))
  ∫ k, ∑ i : Spins 3, if ∀ j, i j ≠ sc then ‖Y k i‖^2 else 0

def scalarBall (c : Constants) (D : ℝ) (u : Sector 2) : Prop :=
  Ordered (cartesian c u) ∧
    ∀ᵐ k ∂volume, ∀ i, u k i ≠ 0 → allScalar i ∧ (total k).1 ≤ D

def UniformPairLoss (q : Packets y) : Prop :=
  ∃ b : ℝ, ∀ D ≥ (0 : ℝ), ∃ C > (0 : ℝ), ∀ᶠ a in 𝓝[>] (0 : ℝ),
    ∀ u, scalarBall c D u →
      tripleMass q a u ≤ C * a^8 * (1+|Real.log a|)^b * ‖q.inject 2 u‖^2

/-- The specified comparison and the additional probability estimate (`sp:II:probability`)
use the same y, q and g. -/
def BookPair (c : Constants) (A : CollisionData) :=
  ∃ (y : Realized c) (q : Packets y) (g : Factors y) (w : Field y)
    (z : Residues q g w) (m : Ends z),
    FullFit y.Q.cutoff y.C y.Q.embed ∧ IdentityInjections y ∧
    GeneratorLaw q A false ∧ CompleteWaves q g ∧ DeflectionLaw q A ∧
    PoleCorrelation w ∧ FieldWaves m ∧ UniformPairLoss q ∧
    (∀ U V : Set (Shell 2), Hard U V →
      ∃ B b : ℝ, ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ u v, supported U u → supported V v →
        ‖⟪q.trial a v, (collision y 1 - 1) (q.trial a u)⟫_ℂ / Complex.I -
          a^2 * bracketTree q u v‖ ≤ B * a^4 * (1+|Real.log a|)^b *
          normSector (cartesian c u) * normSector (cartesian c v)) ∧
    ∀ d > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ u v, aroundFive d (199/10000) δ u v →
      ∃ B b : ℝ, ∀ᶠ a in 𝓝[>] (0 : ℝ), tripleMass q a u ≤ B * a^8 * (1+|Real.log a|)^b

theorem BookPair.comparison {A : CollisionData} (h : BookPair c A) : PairComparison (c := c) A := by
  obtain ⟨y, q, g, _, _, _, fit, injection, gen, waves, deflect, _, _, _, four, near⟩ := h
  exact ⟨y, fit, injection, q, g, gen, waves, deflect, four, near⟩

theorem UniformPairLoss.normalized (q : Packets y) (h : UniformPairLoss q) :
    ∃ b : ℝ, ∀ D ≥ (0 : ℝ), ∃ C > (0 : ℝ), ∀ᶠ a in 𝓝[>] (0 : ℝ),
      ∀ u, scalarBall c D u → ‖q.inject 2 u‖ = 1 →
        tripleMass q a u ≤ C * a^8 * (1+|Real.log a|)^b := by
  obtain ⟨b, h⟩ := h
  refine ⟨b, fun D hD => ?_⟩
  obtain ⟨C, pos, late⟩ := h D hD
  refine ⟨C, pos, ?_⟩
  filter_upwards [late] with a ha u hu unit
  simpa only [unit, one_pow, mul_one] using ha u hu

end QG.Canonical
