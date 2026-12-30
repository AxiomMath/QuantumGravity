import QG.Scalar.Fields.Flight.Corrections.FlightFrameSeparable
import QG.Scalar.Fields.Flight.Corrections.FlightFramePlaneSolve

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Canonical Canonical.BH.RegularFlow QG.Geometry QG.Scalar.Geometry
open QG.Scalar.Geometry.Dirichlet

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000


open scoped ContDiff ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {I : Set E}

open Matrix QG.Geometry.Hamiltonian

theorem flight_frame_separable_off (c : Constants)
    {ψ : E → Function3} (hψ : FlightFrameAtInfinity I ψ 1)
    (hi : FlightFrameAtInfinity I (fun t x => (ψ t x)⁻¹) 1)
    {g : E → Space3 → Space3 → Option Axis → ℝ} {d : Space3 → Option Axis → ℝ}
    (hg : ∀ i, FlightFrameSeparable I (fun t x k => (g t x k i : ℂ)) (fun k => (d k i : ℂ)))
    (j : Option Axis) :
    FlightFrameSeparable I (fun t x k =>
      (flightFrameOffInverse c (ψ t x) (fun i => k i) (g t x k) j : ℂ))
      (fun k => (flightFrameOffInverse c 1 (fun i => k i) (d k) j : ℂ)) := by
  let N : Space3 → ℝ := fun k => ∑ i : Axis, (k i) ^ 2
  have hCoord (i : Axis) : ContDiff ℝ ∞ (fun k : Space3 => k i) :=
    (EuclideanSpace.proj i : Space3 →L[ℝ] ℝ).contDiff
  have hN : ContDiff ℝ ∞ N :=
    ContDiff.sum fun i _ => (hCoord i).pow 2
  have hNne (k : Space3) (hk : k ∈ ({0}ᶜ : Set Space3)) : N k ≠ 0 := by
    rw [show N k = ‖k‖ ^ 2 from (EuclideanSpace.real_norm_sq_eq k).symm]
    exact pow_ne_zero _ (norm_ne_zero_iff.mpr (by simpa using hk))
  have hInv (a : ℝ) (ha : a ≠ 0) : ContDiffOn ℝ ∞ (fun k => (a * N k)⁻¹) {0}ᶜ :=
    (contDiffOn_const.mul hN.contDiffOn).inv fun k hk => mul_ne_zero ha (hNne k hk)
  have hMomentum {f : Space3 → ℝ} (hf : ContDiffOn ℝ ∞ f {0}ᶜ) :
      FlightFrameSeparable I (fun _ _ k => (f k : ℂ)) (fun k => (f k : ℂ)) :=
    .momentum (Complex.ofRealCLM.contDiff.comp_contDiffOn hf)
  cases j with
  | none =>
    have hScale := hMomentum ((contDiffOn_const (c := -c.gamma)).mul (hInv 2 (by norm_num)))
    have hSquare := FlightFrameSeparable.spatial (hψ.mul hψ)
    refine (((hScale.mul hSquare).mul (hg none))).congr ?_ ?_
    · intro t _ x k _
      simp only [flightFrameOffInverse, N, div_eq_mul_inv]
      push_cast
      ring
    · intro k _
      simp only [flightFrameOffInverse, N, div_eq_mul_inv]
      push_cast
      ring
  | some i =>
    have hSum := FlightFrameSeparable.sum (Finset.univ : Finset Axis) fun l _ =>
      (hMomentum (hCoord l).contDiffOn).mul (hg (some l))
    have hRow := hMomentum (((hCoord i).contDiffOn.mul (hInv 4 (by norm_num))).neg)
    have hNumerator := (hg (some i)).add (hRow.mul hSum)
    have hInverseSquare := hi.mul hi
    have hInverseFourth := FlightFrameSeparable.spatial (hInverseSquare.mul hInverseSquare)
    have hDenom := (hMomentum (hInv 2 (by norm_num))).mul hInverseFourth
    have hDenomInv (p r : ℝ) : (2 * p ^ 4 * r)⁻¹ = (2 * r)⁻¹ * (p⁻¹) ^ 4 := by
      rw [show 2 * p ^ 4 * r = p ^ 4 * (2 * r) by ring, _root_.mul_inv_rev, ← inv_pow]
    refine (hNumerator.mul hDenom).congr ?_ ?_
    · intro t _ x k _
      simp only [flightFrameOffInverse, N, div_eq_mul_inv, hDenomInv]
      push_cast
      ring
    · intro k _
      simp only [flightFrameOffInverse, N, div_eq_mul_inv, hDenomInv]
      push_cast
      ring

end QG.Scalar.Fields
