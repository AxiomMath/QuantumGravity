import QG.Scalar.BlackHoles.Binding.Vacancies.BindingBandGraph
import QG.Scalar.BlackHoles.Binding.Vacancies.BindingHeadCopies
import QG.Scalar.BlackHoles.Binding.Vacancies.BindingPhysicalLevels

/-! The verified physical binding, its ordinary graph bounds, and the remaining
true-generator estimate on the exact transported fixed band. -/

noncomputable section

open Filter MeasureTheory Set ContinuousLinearMap QG.ScalarModel QG.ScalarModel.BH
open QG.Canonical.BindingRanges

namespace QG.Scalar.Binding.BindingInstallation

open private fixedProjection from QG.Scalar.BlackHoles.Binding.Vacancies.BindingHeadBins
open private unitaryOp_mul_fixed from QG.Scalar.BlackHoles.Binding.Vacancies.BindingChainAssembly

variable {c : Constants} {x : Realized c} {f : Factors x}
  {b : Radius} {p : Body.Calibration b} {j : ℕ}
  {G : FixedCompression.Inputs p x j} (A : BindingChainAssembly.Inputs G)

theorem normalized_energy_event (U : Set ℝ) :
    (normalizedOrdinaryKinetic x).P U = x.F.energy.P ((fun e : ℝ => e / c.mass) ⁻¹' U) := by
  change x.F.energy.P ((fun e : ℝ => c.mass⁻¹ * e) ⁻¹' U) = _
  congr 1
  ext e
  rw [mem_preimage, mem_preimage, div_eq_mul_inv, mul_comm]

/-- Match ordinary kinetic events on every refined fixed bin of the physical
unitary. The exact support for individual rows suffices for their full sum. -/
theorem preserves_bin (hf : f.binding = BindingChainAssembly.unitary A)
    (support : BindingCompletionGraph.ExactBinSupport G A.head)
    (i : ℕ) (k : Fin (BindingMesh.count i)) (v : x.H.E) (hv : G.fixed v = v)
    (hcut : (FixedCompression.spectrum G).P (BindingMesh.bin i k) v = v) :
    (normalizedOrdinaryKinetic x).P (BindingMesh.bin i k) (f.binding v) = f.binding v := by
  let B := FixedCompression.spectrum G
  let E := B.P (BindingMesh.bin i k)
  let U := unitaryOp f.binding
  let N := (normalizedOrdinaryKinetic x).P (BindingMesh.bin i k)
  have hBind : ∀ w, U (G.fixed w) = A.head w := by
    intro w
    rw [show U = unitaryOp (BindingChainAssembly.unitary A) from congrArg unitaryOp hf]
    exact DFunLike.congr_fun (unitaryOp_mul_fixed A) w
  have hfix (a : BindingHeadBins.Index) (w : x.H.E) :
      G.fixed (BindingHeadBins.projection G a w) = BindingHeadBins.projection G a w := by
    have h := congrArg star (BindingHeadBins.projection_fixed G a)
    have he : G.fixed * BindingHeadBins.projection G a = BindingHeadBins.projection G a := by
      simpa only [star_mul, (fixedProjection G).isSelfAdjoint.star_eq,
        (BindingHeadBins.isStarProjection G a).isSelfAdjoint.star_eq] using h
    exact DFunLike.congr_fun he w
  have hsum : HasSum (fun a => U (BindingHeadBins.projection G a v)) (U v) := by
    simpa only [hv] using (BindingHeadBins.sum_components G v).mapL U
  apply (hsum.mapL N).unique
  apply hsum.congr_fun
  intro a
  by_cases ha : (⟨i, k⟩ : BindingHeadBins.PriceBin) = a.2
  · have hsource := hBind (BindingHeadBins.projection G a v)
    rw [hfix] at hsource
    change N (U (BindingHeadBins.projection G a v)) =
      U (BindingHeadBins.projection G a v)
    rw [hsource]
    change (normalizedOrdinaryKinetic x).P (BindingHeadBins.window ⟨i, k⟩)
      (A.head (BindingHeadBins.projection G a v)) = A.head (BindingHeadBins.projection G a v)
    rw [ha, normalized_energy_event]
    exact support a ⟨BindingHeadBins.projection G a v, ⟨v, rfl⟩⟩
  · have hzero : BindingHeadBins.projection G a v = 0 := by
      have h := BindingHeadBins.bin_cut_projection G ⟨i, k⟩ a
      change E * BindingHeadBins.projection G a =
        if (⟨i, k⟩ : BindingHeadBins.PriceBin) = a.2 then BindingHeadBins.projection G a else 0 at h
      have hE : star E = E := (B.symm _ measurableSet_Ico).star_eq
      have he : BindingHeadBins.projection G a * E = 0 := by
        simpa only [ha, ite_false, star_zero, star_mul, hE,
          (BindingHeadBins.isStarProjection G a).isSelfAdjoint.star_eq] using congrArg star h
      have hf' := DFunLike.congr_fun he v
      change BindingHeadBins.projection G a (E v) = 0 at hf'
      rwa [hcut] at hf'
    change N (U (BindingHeadBins.projection G a v)) =
      U (BindingHeadBins.projection G a v)
    rw [hzero, map_zero, map_zero]

/-- The same narrow-cut premise needed by the canonical assignment follows
from a graph estimate on the installed physical images. -/
theorem rapid (hf : f.binding = BindingChainAssembly.unitary A)
    (hInstalled : x.J = f.finalMap)
    (hUnmoved : ∀ v, f.occupied (G.fixed v) = G.fixed v ∧ f.finalMap (G.fixed v) = f.stopped (G.fixed v))
    (support : BindingCompletionGraph.ExactBinSupport G A.head)
    (physical : RapidInstalledKineticGraph x G.fixed (FixedCompression.spectrum G)
      (unitaryOp f.binding) ((f.placement.trans f.regular).trans f.particle)) :
    RapidFixedPriceGraph x G.fixed (FixedCompression.spectrum G) :=
  rapidFixedPriceGraph_of_factors x f G.fixed (FixedCompression.spectrum G) (fixedProjection G)
    (fun _ hU => FixedCompression.fixedSpectral G hU) hInstalled hUnmoved
    (preserves_bin A hf support) physical

/-- Install the canonical compression and chains with the physical graph
premise at the same realization and factors. -/
def assigned (hf : f.binding = BindingChainAssembly.unitary A)
    (hInstalled : x.J = f.finalMap)
    (hUnmoved : ∀ v, f.occupied (G.fixed v) = G.fixed v ∧ f.finalMap (G.fixed v) = f.stopped (G.fixed v))
    (support : BindingCompletionGraph.ExactBinSupport G A.head)
    (physical : RapidInstalledKineticGraph x G.fixed (FixedCompression.spectrum G)
      (unitaryOp f.binding) ((f.placement.trans f.regular).trans f.particle)) :
    Binding (FixedCompression.assignment G
      (BindingChainAssembly.completion A hf hUnmoved (rapid A hf hInstalled hUnmoved support physical))) :=
  BindingChainAssembly.assemble A hf hUnmoved (rapid A hf hInstalled hUnmoved support physical)

end QG.Scalar.Binding.BindingInstallation
