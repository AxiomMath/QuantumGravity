import QG.Scalar.Measurements.Stations.AngularModes.StationAngularExpansionJet
import QG.Scalar.Measurements.Stations.AngularModes.StationAngularLower

/-! Differential expansions for the powers of minus the spherical Laplacian
and for the squared odd multiplier used in the Gram entries. -/

noncomputable section

open QG.ScalarModel
open scoped ContDiff

namespace QG.Scalar.Measurements.Stations

open private stationAngularFactor_apply from QG.Scalar.Measurements.Stations.AngularModes.StationAngularLower

set_option autoImplicit false

namespace StationAngularExpansion

variable {A : Function3} {d : ℕ} {T : Function3 → Function3}

/-- The ambient expression used in the trace pairing has smooth coefficients.
Each application increases the maximal frequency degree by two. -/
theorem laplace (h : StationAngularExpansion A d T) (hs : ∀ x ∈ tsupport A, x 0 ≠ 0) :
    StationAngularExpansion A (d+2) (fun f => QG.Scalar.Laboratory.angularLaplace (T f)) := by
  have hc (i : Axis) : ContDiff ℝ ∞ (fun x : Space3 => x i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  have h₂ (i k : Axis) := (h.derivative hs i).derivative hs k
  have hRad := axes fun i => axes fun k => (h₂ i k).mul ((hc i).mul (hc k))
  have hTr := axes fun i => h₂ i i
  have hLin := axes fun i => (h.derivative hs i).raise.mul (hc i)
  exact (hRad.sub hTr).add (hLin.mul (c := fun _ => 2) contDiff_const)

theorem iterate (hA : ContDiff ℝ ∞ A) (hs : ∀ x ∈ tsupport A, x 0 ≠ 0) (r : ℕ) :
    StationAngularExpansion A (2*r) (QG.Scalar.Laboratory.angularLaplace^[r]) := by
  induction r with
  | zero => exact start hA
  | succ r ih =>
    rw [Nat.mul_succ,Function.iterate_succ']
    exact ih.laplace hs

theorem oddFactor (hA : ContDiff ℝ ∞ A) (hs : ∀ x ∈ tsupport A, x 0 ≠ 0) :
    StationAngularExpansion A 4 (QG.Scalar.Laboratory.applyAngularPoly QG.Scalar.Laboratory.angularFactorPoly) := by
  have h := (start hA).laplace hs
  have he : QG.Scalar.Laboratory.applyAngularPoly QG.Scalar.Laboratory.angularFactorPoly =
      fun f x => QG.Scalar.Laboratory.angularLaplace (QG.Scalar.Laboratory.angularLaplace f) x - 2 * QG.Scalar.Laboratory.angularLaplace f x :=
    funext fun f => funext (stationAngularFactor_apply f)
  rw [he]
  exact (h.laplace hs).sub (h.raise.raise.mul (c := fun _ => 2) contDiff_const)

end StationAngularExpansion
end QG.Scalar.Measurements.Stations
