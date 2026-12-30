import QG.Scalar.Scattering.Collision.Angular.FullMixedCrossing
import QG.Scalar.Scattering.Collision.Mixed.MixedDuhamelLimit

/-! The two-crossing formula for the actual full mixed collision group. -/

noncomputable section

open Filter NormedSpace
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel

namespace FullCollisionCoreBounds

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData}
variable (h : FullCollisionCoreBounds p A)

/-- The full installed collision evolution restricted by the lab-energy
exhaustion, as an everywhere-defined unitary operator. -/
def fullBandEvolution (D t : ℝ) : Op x.H :=
  unitaryOp ((h.fullSignedFamily h.baseEnergyFamily (mem_energyBelow (x := x))).cutoffGroup D t)

theorem fullBandEvolution_eq_collision {D : ℝ} (t : ℝ) {v : x.H.E}
    (hv : boundedEnergy x D v) :
    h.fullBandEvolution D t v = collision h.fullSignedRealization t v :=
  tendsto_nhds_unique (h.fullBandCompression_exp_tendsto D t v)
    (h.fullBandCompression_exp_tendsto_on_energy t hv)

private theorem mixedBandProjection_isStarProjection (D : ℝ) :
    IsStarProjection (fullMixedBandProjection x D) :=
  ⟨fullMixedBandProjection_idempotent x D, fullMixedBandProjection_selfAdjoint x D⟩

private theorem mixedBandDiagonal_eventually (D : ℝ) :
    ∀ᶠ N in atTop, fullMixedBandProjection x D * h.fullBandCompression D N *
      fullMixedBandProjection x D = h.mixedBandDiagonal D :=
  (eventually_ge_atTop (2 : ℕ)).mono fun _ hN => h.mixedBandDiagonal_eq D hN

/-- The full mixed compression differs from its isolated adjusted
diagonal evolution by two crossings through the full signed group. -/
theorem mixedBandCompression_duhamel (hreserve : OrdinaryBandReserve p A)
    {D t : ℝ} (hD : 0 ≤ D) (ht : 0 ≤ t) (w : x.H.E) :
    let P := fullMixedBandProjection x D
    let B := h.mixedBandDiagonal D
    let V := h.mixedBandCrossing D
    let U (s : ℝ) := exp (s • (Complex.I • B))
    (P * (h.fullBandEvolution D t - 1) * P - (U t - 1)) w =
      -(∫ s₂ in 0..t, ∫ s₁ in 0..s₂,
        (U (t - s₂) * V.adjoint * h.fullBandEvolution D (s₂ - s₁) * V * U s₁) w) :=
  strong_limit_exponential_compression_duhamel (h.fullBandCompression D)
    (fullMixedBandProjection x D) (h.mixedBandDiagonal D) (h.mixedBandCrossing D)
    (h.fullBandEvolution D) (h.fullBandCompression_selfAdjoint D)
    (mixedBandProjection_isStarProjection (x := x) D) (h.mixedBandDiagonal_eventually D)
    (h.mixedBandCrossing_tendsto hreserve hD) (h.fullBandCompression_exp_tendsto D) ht w

/-- The exact full signed collision correction is quadratic in the
off-diagonal column on the selected lab-energy band. -/
theorem norm_mixedBandCompression_le (hreserve : OrdinaryBandReserve p A)
    {D t : ℝ} (hD : 0 ≤ D) (ht : 0 ≤ t) :
    let P := fullMixedBandProjection x D
    let B := h.mixedBandDiagonal D
    ‖P * (h.fullBandEvolution D t - 1) * P - (exp (t • (Complex.I • B)) - 1)‖ ≤
      t ^ 2 / 2 * ‖h.mixedBandCrossing D‖ ^ 2 :=
  strong_limit_norm_exponential_compression_le (h.fullBandCompression D)
    (fullMixedBandProjection x D) (h.mixedBandDiagonal D) (h.mixedBandCrossing D)
    (h.fullBandEvolution D) (h.fullBandCompression_selfAdjoint D)
    (mixedBandProjection_isStarProjection (x := x) D) (h.mixedBandDiagonal_eventually D)
    (h.mixedBandCrossing_tendsto hreserve hD) (h.fullBandCompression_exp_tendsto D) ht

end FullCollisionCoreBounds

end QG.Scalar.Scattering
