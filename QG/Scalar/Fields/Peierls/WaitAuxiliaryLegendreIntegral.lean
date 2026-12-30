import QG.Scalar.Fields.Peierls.WaitAuxiliaryDefectDensity
import QG.Scalar.Fields.Peierls.WaitAuxiliaryCanonicalPair
import QG.Scalar.Fields.Peierls.WaitAuxiliaryEulerBridge
import QG.Scalar.Fields.Peierls.WaitAuxiliaryKinetic

/-! Compact spatial integration in the first-order ADM comparison. -/

noncomputable section

open Filter MeasureTheory Matrix Set
open scoped ContDiff Topology

namespace QG.Scalar.Fields

open ScalarModel Canonical QG.Geometry QG.Geometry.Hamiltonian QG.Geometry.SpatialSimilarity
open QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 500000

/-- Given the local Legendre comparison of the covariant density with
the tested canonical defects, integrate the first-order comparison on
the actual compact auxiliary action. -/
theorem compactAuxiliaryADMFirstVariation_of_densities
    (c : Constants) (y v : Amp) (a w : Auxiliary 2) (b : TestAux)
    (g : ℝ → Metric4) (φ : ℝ → Function4) (W : ℝ → Source) (t : ℝ)
    (F G : ℝ × Space3 → ℝ) {K : Set Space3} (hK : IsCompact K)
    (hF : ∀ᶠ s : ℝ in 𝓝 0, ∀ r, ContDiffAt ℝ 1 F (s,r))
    (hG : ∀ᶠ s : ℝ in 𝓝 0, ∀ r, ContDiffAt ℝ 1 G (s,r))
    (hFOff : ∀ s r, r ∉ K → F (s,r) = 0)
    (hGOff : ∀ s r, r ∉ K → G (s,r) = 0)
    (hMatch : ∀ r, ∃ d, HasDerivAt (fun s => F (s,r)) d 0 ∧ HasDerivAt (fun s => G (s,r)) d 0)
    (hAction : ∀ᶠ s : ℝ in 𝓝 0, compactAuxiliaryActionDerivative c
      (y + s • v) (realizeAux (a + s • w)) b = (∫ r, F (s,r)))
    (hEuler : ∀ᶠ s : ℝ in 𝓝 0, ∀ r, compactEulerPairDensity c g φ W t (s,r) = -G (s,r)) :
    CompactAuxiliaryADMFirstVariation c y v a w b g φ W t := by
  choose d hFd hGd using hMatch
  have hFInt := integral_joint_derivative hK hF hFOff hFd
  have hGInt := integral_joint_derivative hK hG hGOff hGd
  have hA := hFInt.congr_of_eventuallyEq hAction
  have hE : (fun s => ∫ r, compactEulerPairDensity c g φ W t (s,r)) =ᶠ[𝓝 0]
      fun s => -(∫ r, G (s,r)) := by
    filter_upwards [hEuler] with s hs
    simp_rw [hs, integral_neg]
  simpa only [CompactAuxiliaryADMFirstVariation, add_neg_cancel] using
    hA.fun_add (hGInt.neg.congr_of_eventuallyEq hE)

end QG.Scalar.Fields
