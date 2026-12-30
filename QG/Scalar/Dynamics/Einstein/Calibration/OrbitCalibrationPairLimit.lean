import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationPairPolar
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationInnerDual

/-! At a fixed bank and position, the inner pairing converges on bounded tests. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Scattering.ParticleCalibration

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 850000

local notation "E" => (screenSpace : Type)

private theorem orbit_inner_limit_of_bound (j : ℕ) (p : Space3) (x : E)
    {ℓ : ℕ → ℝ} (hℓ : Tendsto ℓ atTop atTop) (v : ℕ → E) {R : ℝ}
    (hR : 0 ≤ R) (hv : ∀ n, ‖v n‖ ≤ R) :
    Tendsto (fun n => (∑ t : Index j, orbitInnerPair t (ℓ n) (frameRep x) (frameRep (v n)) p) -
      orbitTaperForm j 0 x (v n)) atTop (𝓝 0) := by
  let e (t : Index j) (n : ℕ) := orbitInnerPair t (ℓ n) (frameRep x) (frameRep (v n)) p -
    (pairAmp (weightAmp (pairTaper t) (frameRep x)) (weightAmp (pairTaper t) (frameRep (v n)))).re
  have hEach (t : Index j) : Tendsto (e t) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have hDen : 0 < R + 1 := add_pos_of_nonneg_of_pos hR one_pos
    have hη : 0 < ε / (R + 1) := div_pos hε hDen
    filter_upwards [hℓ.eventually
      (orbit_calibration_inner_dual_uniform t p (screen_valid x) hη)] with n hn
    rw [Real.dist_eq, sub_zero]
    calc
      |e t n| ≤ (ε / (R + 1)) * normAmp (frameRep (v n)) := hn _ (screen_valid (v n))
      _ ≤ (ε / (R + 1)) * R := by
        rw [orbit_screen_norm]
        exact mul_le_mul_of_nonneg_left (hv n) hη.le
      _ < (ε / (R + 1)) * (R + 1) := mul_lt_mul_of_pos_left (lt_add_one _) hη
      _ = ε := div_mul_cancel₀ _ hDen.ne'
  have hEq (n : ℕ) : (∑ t : Index j, orbitInnerPair t (ℓ n) (frameRep x) (frameRep (v n)) p) -
      orbitTaperForm j 0 x (v n) = ∑ t : Index j, e t n := by
    rw [← orbit_inner_polar j x (v n)]
    simp only [e, Finset.sum_sub_distrib]
  simp_rw [hEq]
  simpa only [Finset.sum_const_zero] using
    tendsto_finsetSum (Finset.univ : Finset (Index j)) (fun t _ => hEach t)

/-- The fixed inner input converges against an arbitrary sequence in the
unit ball, with the taper evaluated on the same moving sequence. -/
theorem orbit_inner_limit (j : ℕ) (p : Space3) (x : E) {ℓ : ℕ → ℝ}
    (hℓ : Tendsto ℓ atTop atTop) (v : ℕ → E) (hv : ∀ n, ‖v n‖ ≤ 1) :
    Tendsto (fun n => (∑ t : Index j, orbitInnerPair t (ℓ n) (frameRep x) (frameRep (v n)) p) -
      orbitTaperForm j 0 x (v n)) atTop (𝓝 0) :=
  orbit_inner_limit_of_bound j p x hℓ v zero_le_one hv

/-- On a fixed diagonal, the position density converges to the tapered mass. -/
theorem orbit_inner_diag_limit (j : ℕ) (p : Space3) (x : E) {ℓ : ℕ → ℝ}
    (hℓ : Tendsto ℓ atTop atTop) :
    Tendsto (fun n => ∑ t : Index j, orbitInnerPair t (ℓ n) (frameRep x) (frameRep x) p)
      atTop (𝓝 (orbitTaperForm j 0 x x)) := by
  have h := orbit_inner_limit_of_bound j p x hℓ (fun _ => x) (norm_nonneg x) (fun _ => le_rfl)
  simpa only [sub_add_cancel, zero_add] using h.add_const (orbitTaperForm j 0 x x)

end QG.Scalar.Dynamics.Einstein
