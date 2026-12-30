import QG.Scalar.Laboratory.Communication.Probes.Expansion
import QG.Scalar.Laboratory.Communication.Probes.PairFlight
import QG.Scalar.Laboratory.Communication.Probes.ShearMode

/-! Finite sums for the cubic and quartic normal products on actual free flights. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace ComplexConjugate Topology

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Boson Boson.Removal Fields QG.Spectral

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

open ProbeTerm

variable {c : Constants} {H : Hilbert} {K : Shell 3 → Spins 3 → ℂ} {R : Smoothing}

theorem pair_expansion (hL : ∀ n r s, MemLp (shearPlane c K R n r s) 2 volume) :
    Expansion (planePair (shearPlane c K R))
      (fun q : Spins 3 × Bool × Bool => 3 * legCoefficient q.2.1 * legCoefficient q.2.2)
      (fun q => pairFlight c K R q.1 q.2.1 q.2.2) := by
  intro n p f g hf hg
  simp only [planePair, planes, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun s _ =>
    pairFlight_eq s n p (hL n p.2 s) (shearPlane_real c K R n p.2 s) hf hg

theorem plane_products {S : Sectors H} (hL : ∀ n r s, MemLp (shearPlane c K R n r s) 2 volume)
    (hThree : ∀ j a s e b, SymbolPrice c S R
      (linearFlight c R j a * pairFlight c K R s e b))
    (hFour : ∀ s e b t d a, SymbolPrice c S R
      (pairFlight c K R s e b * pairFlight c K R t d a)) :
    (∀ j, SymbolPrice c S R (linearTerm c R j * planePair (shearPlane c K R))) ∧
      SymbolPrice c S R (planePair (shearPlane c K R) ^ 2) := by
  have hPair := pair_expansion hL
  refine ⟨fun j => (linear_expansion c R j).product hPair (fun a q => ?_), ?_⟩
  · exact hThree j a q.1 q.2.1 q.2.2
  · simpa only [pow_two] using
      hPair.product hPair (fun q u => hFour q.1 q.2.1 q.2.2 u.1 u.2.1 u.2.2)

end QG.Scalar.Measurements.Laboratory
