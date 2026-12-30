import QG.Approximation.Regulators.ShapedInterpolation
import QG.Approximation.Regulators.BoxCutoff
import QG.Approximation.Regulators.Adjustment

/-! Separate the choice of all divided errors from the single positive scale at a step. Impose the old-site coefficient prices before seeing the interpolants. -/

noncomputable section
open Filter Finset
open scoped Topology
namespace QG.Approximation
open ScalarModel QG.Geometry QG.Oscillator

variable {c : Constants} {J D i : ℕ} {μ : ℝ}

def Within (c : Constants) (A : Counts) (J D : ℕ)
    (e : ℕ → SymbolPoly (A.g+A.s)) :=
  ∀ d ∈ Ioc J D, AtWidth c A.g A.s A.both d (e d)

def LayerCosts (c : Constants) (A : Counts) (J D : ℕ) (μ : ℝ) :=
  ∀ d ∈ Ioc J D, ∀ v, AtWidth c A.g A.s A.both d v →
    layerPrice c.quantum (coordinates (A.g+A.s)) d (withPadding μ d v) ≤ Cutoffs.dyadic d

theorem small_layer_costs (c : Constants) (i J D : ℕ) :
    ∀ᶠ μ in 𝓝[>] (0:ℝ), ∀ A, A.index ≤ i → LayerCosts c A J D μ :=
  eventually_counts i (P := fun A μ => LayerCosts c A J D μ) fun A _ =>
    small_layers c.quantum (coordinates _) A.both J D

theorem common_width (c : Constants) (i : ℕ) :
    ∃ ε : ℕ → ℝ, (∀ d, 0 < ε d) ∧
      ∀ A : Counts, A.index ≤ i → ∀ d, ε d ≤ dividedWidth c A.g A.s A.both d := by
  have aux (d : ℕ) : ∃ t : ℝ, 0 < t ∧
      ∀ A : Counts, A.index ≤ i → t ≤ dividedWidth c A.g A.s A.both d := by
    have small : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ A : Counts, A.index ≤ i →
        t ≤ dividedWidth c A.g A.s A.both d :=
      eventually_counts i (P := fun A t => t ≤ dividedWidth c A.g A.s A.both d) fun A _ =>
        (eventually_le_nhds (dividedWidth_pos c A.g A.s A.both d)).filter_mono nhdsWithin_le_nhds
    have hp : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
    exact (hp.and small).exists
  choose ε hε he using aux
  exact ⟨ε,hε,fun A hA d => he d A hA⟩

end QG.Approximation
