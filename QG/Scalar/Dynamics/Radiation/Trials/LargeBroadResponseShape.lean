import QG.Scalar.Laboratory.Newton.Flow.NewtonFreeFlight

/-! The normalized free profile converges in every weighted norm at convergent dates. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Fields Canonical.BH.RegularFlow
open QG.Scalar.Geometry (xNorm_add_le xNorm_nonneg x_smul)
open QG.Scalar.Geometry.Dirichlet (x_sub xNorm_sub_tendsto_of_coordinates)
open QG.Scalar.Laboratory (newton_free_flight_hasDerivAt)

set_option autoImplicit false

theorem broad_response_shape {u : Amp} {T : ℝ} {y : ℕ → ℝ → Amp} {b : ℕ → ℝ}
    (hu : SmoothEnergy u)
    (hy : ∀ᶠ n in atTop, ∀ s ∈ uIcc (0:ℝ) T, SmoothEnergy (y n s))
    (h : ∀ m, ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ s ∈ uIcc (0:ℝ) T,
      xNorm m ((b n)⁻¹ • y n s - freeFlight s u) ≤ ε)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {s : ℕ → ℝ} (hs : ∀ n, s n ∈ uIcc (0:ℝ) T)
    {t : ℝ} (ht : Tendsto s atTop (𝓝 t)) (m : ℕ) :
    Tendsto (fun n => xNorm m ((b (φ n))⁻¹ • y (φ n) (s n) - freeFlight t u)) atTop (𝓝 0) := by
  have hFlight : Tendsto (fun n => xNorm m (freeFlight (s n) u - freeFlight t u)) atTop (𝓝 0) :=
    xNorm_sub_tendsto_of_coordinates (u := fun n => freeFlight (s n) u)
      (freeFlight_X t (hu m)) (Eventually.of_forall fun n => freeFlight_X (s n) (hu m))
      ((newton_free_flight_hasDerivAt hu m t).continuousAt.tendsto.comp ht)
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  have hφTop := hφ.tendsto_atTop
  filter_upwards [hφTop.eventually hy, hφTop.eventually (h m (ε / 2) (half_pos hε)),
    hFlight.eventually_lt_const (half_pos hε)] with n hyₙ hₙ hFlightₙ
  let v : Amp := (b (φ n))⁻¹ • y (φ n) (s n)
  let w : Amp := freeFlight (s n) u
  have hv : X m v := x_smul _ (hyₙ (s n) (hs n) m)
  have hw : X m w := freeFlight_X (s n) (hu m)
  change dist (xNorm m (v - freeFlight t u)) 0 < ε
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (xNorm_nonneg _ _)]
  calc
    xNorm m (v - freeFlight t u) = xNorm m ((v - w) + (w - freeFlight t u)) := by
      rw [sub_add_sub_cancel]
    _ ≤ xNorm m (v - w) + xNorm m (w - freeFlight t u) :=
      xNorm_add_le (x_sub hv hw) (x_sub hw (freeFlight_X t (hu m)))
    _ < ε / 2 + ε / 2 := add_lt_add_of_le_of_lt (hₙ (s n) (hs n)) hFlightₙ
    _ = ε := add_halves ε

end QG.Scalar.Dynamics.Radiation
