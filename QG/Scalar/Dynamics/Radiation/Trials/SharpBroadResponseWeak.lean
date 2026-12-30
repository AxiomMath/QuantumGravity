import QG.Scalar.Laboratory.Newton.Flow.NewtonFreeFlight
import QG.Scalar.Laboratory.Newton.Flow.NewtonVelocityAccuracy

/-! Uniform control of the flight derivative from bounded order-two data. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Fields Scattering Canonical.BH.RegularFlow Geometry.Dirichlet
open QG.Scalar.Geometry (coordinates_norm_le_xNorm lower_X xNorm_le_coordinates)
open QG.Scalar.Laboratory (newton_free_flight_xNorm newton_split_accuracy)
open private weakNorm weakNorm_physical from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear

set_option autoImplicit false

/-- Weak smallness along subsequences at convergent dates controls the
flight derivative uniformly on the signed segment. -/
theorem broad_response_weak {T : ℝ} {g : ℕ → ℝ → ↥freeSpace}
    (hb : ∃ C ≥ (0:ℝ), ∀ᶠ n in atTop, ∀ s ∈ uIcc (0:ℝ) T, ‖g n s‖ ≤ C)
    (h : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ s : ℕ → ℝ, (∀ n, s n ∈ uIcc (0:ℝ) T) →
      ∀ t ∈ uIcc (0:ℝ) T, Tendsto s atTop (𝓝 t) →
        Tendsto (fun n => weakNorm (g (φ n) (s n))) atTop (𝓝 0)) :
    ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ s ∈ uIcc (0:ℝ) T,
      ‖flightSpeed (T-s) (g n s : Phase)‖ ≤ ε := by
  classical
  intro ε hε
  by_contra hFail
  obtain ⟨φ, hφ, hBad⟩ := extraction_of_frequently_atTop (not_eventually.mp hFail)
  have hChoose (n : ℕ) : ∃ s ∈ uIcc (0:ℝ) T,
      ε < ‖flightSpeed (T-s) (g (φ n) s : Phase)‖ := by
    obtain ⟨s, hs⟩ := not_forall.mp (hBad n)
    exact ⟨s, (not_imp.mp hs).1, lt_of_not_ge (not_imp.mp hs).2⟩
  choose d hd hLarge using hChoose
  obtain ⟨t, ht, ψ, hψ, hDate⟩ := isCompact_uIcc.tendsto_subseq hd
  have hIndex := hφ.comp hψ
  obtain ⟨C, hC, hBound⟩ := hb
  obtain ⟨η, hη, hAccuracy⟩ := newton_split_accuracy 1
    (mul_nonneg (Real.sqrt_nonneg (Fintype.card Component)) hC) (show 0 < ε/3 by positivity)
  have hStrong : ∀ᶠ n in atTop, ‖g (φ (ψ n)) (d (ψ n))‖ ≤ C :=
    (hIndex.tendsto_atTop.eventually hBound).mono fun n hn => hn (d (ψ n)) (hd (ψ n))
  have hWeak : Tendsto (fun n => weakNorm (g (φ (ψ n)) (d (ψ n)))) atTop (𝓝 0) :=
    h (φ ∘ ψ) hIndex (d ∘ ψ) (fun n => hd (ψ n)) t ht hDate
  obtain ⟨n, hN, hW⟩ := (hStrong.and (hWeak.eventually_le_const hη)).exists
  obtain ⟨y, hy, hCoord⟩ := freeSpace_realize (g (φ (ψ n)) (d (ψ n))).property
  have hPoint : trialStrongPoint hy = g (φ (ψ n)) (d (ψ n)) := Subtype.ext hCoord
  rw [← hPoint, weakNorm_physical hy] at hW
  have hOrderTwo : xNorm 2 y ≤ Real.sqrt (Fintype.card Component) * C := by
    refine (xNorm_le_coordinates hy).trans ?_
    rw [hCoord]
    exact mul_le_mul_of_nonneg_left hN (Real.sqrt_nonneg _)
  have hOrderOne := hAccuracy hy hOrderTwo hW
  have hAxis (j : Axis) := spatialAxis_bound 0 j (lower_X (by decide : 1 ≤ 2) hy).1
  have hVector := vectorField_bound_of_spatial 0 (fun j => (hAxis j).1)
  apply (not_lt_of_ge ?_) (hLarge (ψ n))
  rw [← hCoord, flightSpeed_coordinates (T - d (ψ n)) hy]
  calc
    ‖coordinates 0 (freeFlight (T - d (ψ n)) (vectorField y))‖ ≤
        xNorm 0 (freeFlight (T - d (ψ n)) (vectorField y)) :=
      coordinates_norm_le_xNorm (freeFlight_X _ hVector.1)
    _ = xNorm 0 (vectorField y) := newton_free_flight_xNorm _ _ _
    _ ≤ ∑ j : Axis, xNorm 0 (spatialAxis j y) := hVector.2
    _ ≤ ∑ _ : Axis, ε/3 := Finset.sum_le_sum fun j _ => (hAxis j).2.trans hOrderOne
    _ = ε := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, show Fintype.card Axis = 3 by rfl]
      push_cast
      ring

end QG.Scalar.Dynamics.Radiation
