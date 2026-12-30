import QG.Scalar.Fields.Newton.Cubic.NewtonPlacement
import QG.Scalar.Integration.Experiments.RegisteredCommonChart
import QG.Scalar.Dynamics.Radiation.Counting.SharpMarkedPrefix

/-! The Newton square projection fixes every vector on the rare-return prefix cap. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Integration.Marked

open ScalarModel Boson Witness QG.Approximation
open Fields (responseSquareObservable)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

/-- The low-square test on the registered slab fixes the actual five-map
prefix on the elementary carrier at the same strict square threshold. -/
theorem newton_prefix {c : Constants} {r₀ cap horizon : ℝ}
    (D : RegisteredSlab c r₀ cap horizon) (F : FactorFamily (elementaryBoundary c))
    {axes : WeightedAxes} {m : ℕ → ℕ} (p : CutPlan F.finalLaws axes m)
    (o : OperatingData completedHilbert) {J : ℝ} (hJ : 0 < J)
    (low : Fields.NewtonLowSquare (D.factors F p o) completedSectors J) :
    QG.Scalar.Dynamics.Radiation.RareReturnPrefixSquareFixation F (Real.sqrt (J/2)) := by
  intro v hv
  let t := (J/2)/c.length^2
  have hLength : 0 < c.length := Real.sqrt_pos.mpr (mul_pos c.gravity c.quantum)
  have hProjection : (responseSquareObservable.spectral completedSectors).P (Iio t) v = v := by
    apply completedSectors.ext
    intro n
    filter_upwards [hv n, responseSquareObservable.spectral_event completedSectors
      (Iio t) measurableSet_Iio n v] with k hCap hEvent
    rw [hEvent]
    by_cases hInside : responseSquareObservable.value n k ∈ Iio t
    · rw [ite_eq_left hInside]
    · rw [ite_eq_right hInside]
      funext σ
      change 0 = completedSectors.wave n v k σ
      symm
      by_contra hn
      have hlt := hCap σ hn
      simp only [ScalarModel.BH.frequency, mul_pow, ← Finset.mul_sum, Real.sq_sqrt (half_pos hJ).le] at hlt
      exact hInside ((lt_div_iff₀ (sq_pos_of_pos hLength)).mpr ((mul_comm _ _).trans_lt hlt))
  have hFixed := low v
  change Fields.newtonPlacement (D.factors F p o)
      ((responseSquareObservable.spectral completedSectors).P (Iio t) v) =
    (responseSquareObservable.spectral completedSectors).P (Iio t) v at hFixed
  rw [hProjection] at hFixed
  exact hFixed

end QG.Scalar.Integration.Marked
