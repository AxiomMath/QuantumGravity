import QG.Scalar.Laboratory.Paths.PathOpeningExtension
import QG.Scalar.Laboratory.Paths.PathOpeningValueCore
import QG.Scalar.Laboratory.Paths.PathEntanglement

/-! One application on the four noiseless charts pays both the signed
physical wait and the coherent comparison, before any errors are chosen. -/

noncomputable section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.Paths Boson

variable {c : Constants} {x : Realized c} {f : Factors x}

/-- The same fitted energies used for the limit supply the graph estimate
for the unnormalized densities of the perturbed loads. -/
theorem PathControlledValue.openingGraph {w : Field x} {S : Sectors x.H}
    {l : Layout} {r : ℝ} (value : PathControlledValue w S l r) :
    PathOpeningGraph w S l r := by
  apply pathOpeningGraph_of_controlled
  intro i
  obtain ⟨E, _, bound⟩ := value i
  exact ⟨fun L => L * E L, bound⟩

/-- The true generator is tested once on controlled inputs to each
noiseless load. The reset family and stock are fixed for each reset,
and the same estimate covers every admissible perturbation and wait. -/
theorem gateLimits_of_controlledValue_first (hf : Assigned x f)
    (w : Field x) (S : Sectors x.H) (A : Shear c) (b : WhiteBasis)
    (hc : x.θ.boundary = A.boundary S b) (hs : x.F = S.fock c.hbar)
    {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (form : ∀ v : x.H.E, (∫⁻ u, ENNReal.ofReal u ∂x.D.energy.law (x.J v)) ≤
      ENNReal.ofReal C₀ * (∫⁻ u, ENNReal.ofReal u ∂x.F.energy.law v))
    (inverse : PathFirstInverse x)
    (value : ∀ l : Layout, ∀ᶠ r : ℝ in 𝓝[>] 0, PathControlledValue w S l r) :
    ∀ l : Layout, ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ R : Reset l r c, Canonical.Gate.GateLimit w R := by
  intro l
  filter_upwards [value l, path_delta_eventually_neg x l c.gravity (path_cross_pos l)
    (path_delta_quartic_expansion x l)] with r hv hneg R
  let P := pathPaidReset hf w R S A b hc hs hC₀ form
  have loaded := P.loadedRms_of_openingGraph S A b hc hv.openingGraph
    (P.blankMoments_of_assigned hf S A b hc hs)
  exact P.gateLimit_of_core hf S A b hc hs hC₀ form hneg.ne
    (pathReset_comovingWait_core_of_value hv) (P.waitPrice_of_first inverse loaded)

theorem gateLimits_of_controlledValue (hf : Assigned x f)
    (w : Field x) (S : Sectors x.H) (A : Shear c) (b : WhiteBasis)
    (hc : x.θ.boundary = A.boundary S b) (hs : x.F = S.fock c.hbar)
    {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (form : ∀ v : x.H.E, (∫⁻ u, ENNReal.ofReal u ∂x.D.energy.law (x.J v)) ≤
      ENNReal.ofReal C₀ * (∫⁻ u, ENNReal.ofReal u ∂x.F.energy.law v))
    (inverse : PathInverse x)
    (value : ∀ l : Layout, ∀ᶠ r : ℝ in 𝓝[>] 0, PathControlledValue w S l r) :
    ∀ l : Layout, ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ R : Reset l r c, Canonical.Gate.GateLimit w R :=
  gateLimits_of_controlledValue_first hf w S A b hc hs hC₀ form inverse.first value

end QG.Scalar.Laboratory
