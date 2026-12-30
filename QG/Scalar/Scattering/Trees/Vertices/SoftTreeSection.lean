import QG.Scalar.Scattering.SoftLimits.Packets.SoftTracePrice
import QG.Scalar.Scattering.PhaseSpace.PairRestMeasure

/-! The hard outgoing coefficient and the incident complementary
formation term in the two-date soft experiment. -/

noncomputable section
open MeasureTheory

namespace QG.Scalar.Scattering
open ScalarModel

def softTreeKernel (c : Constants) (u : Sector 2) (q : Shell 2)
    (j : Spins 2) (n : Angle) : ℂ :=
  let p := boostedRestPair (total q) n
  ∑ i, treeEntry c p q i j / 2 * symmetrize u p i

def softHardSection (c : Constants) (u : Sector 2) : Sector 2 :=
  fun q j => ∫ n, softTreeKernel c u q j n ∂phaseTwo

def softIncidentShift (c : Constants) (a t : ℝ) (u : Sector 2) : Sector 3 :=
  fun k j =>
    let q := firstTwo k
    let l := k 2
    ((-c.vertex / (2 * ‖l‖) : ℝ) : ℂ) *
      ∫ n, softTreeKernel c u q (firstTwo j) n *
        (softTrace c a none (boostedRestPair (total q) n) l (j 2) -
          softTrace c a (some t) (boostedRestPair (total q) n) l (j 2)) ∂phaseTwo

end QG.Scalar.Scattering
