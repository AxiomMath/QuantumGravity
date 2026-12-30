import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationPairAverageLimit
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationProjectedBound

/-! Fixed-stage convergence with a moving test in a cubic slot.
The exterior diagonal is the integrable density for the remaining limit. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields
open MeasureTheory Recognition Scattering Scattering.ParticleCalibration QG.Spectral
open scoped ComplexConjugate InnerProductSpace Classical ContDiff
open private orbit_inner_sum_screen_bound from QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationPairAverageLimit
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

local notation "E" => (screenSpace : Type)

theorem orbit_slot_prod_le {n : ℕ} (x : E) (i : Fin n) {v : E} (hv : ‖v‖ ≤ 1) :
    ∏ k, ‖orbitSlot x i v k‖ ≤ (‖x‖+1)^n := by
  have h (k : Fin n) : ‖orbitSlot x i v k‖ ≤ ‖x‖+1 := by
    by_cases hk : k = i
    · simpa only [hk,orbitSlot,Function.update_self] using hv.trans (le_add_of_nonneg_left (norm_nonneg x))
    · simpa only [orbitSlot,Function.update_of_ne hk] using le_add_of_nonneg_right
        (a := ‖x‖) zero_le_one
  simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using
    Finset.prod_le_prod₀ (s := (Finset.univ : Finset (Fin n))) (fun _ _ => norm_nonneg _)
      (fun k _ => h k)

theorem orbit_anchor_plane_limit (c : Constants) (j : ℕ) (x : E) (i : Fin 3)
    {ℓ : ℕ → ℝ} (hl : ∀ n, 0 < ℓ n) (hℓ : Tendsto ℓ atTop atTop)
    (v : ℕ → E) (hv : ∀ n, ‖v n‖ ≤ 1) :
    Tendsto (fun n => orbitAnchorForm c j (hl n) (fun _ => x) (orbitSlot x i (v n)) -
      orbitTaperForm j 0 x x ^ 2 * orbitProjected c j (orbitSlot x i (v n))) atTop (𝓝 0) := by
  let z n := orbitSlot x i (v n)
  let I (n : ℕ) (p : Space3) := ∑ t : Index j, orbitInnerPair t (ℓ n) (frameRep x) (frameRep x) p
  let P (n : ℕ) (p : Space3) := orbitPlanes c j (hl n) p (z n)
  let Q n := orbitProjected c j (z n)
  let A := orbitTaperForm j 0 x x
  let g n p := I n p * P n p - A * Q n
  obtain ⟨C,hC,h⟩ := orbit_plane_uniform c
  let M := C * (‖x‖+1)^3
  have hP (n : ℕ) (p : Space3) : |P n p| ≤ M := ((h j (z n)).2 (hl n) p).trans
    (mul_le_mul_of_nonneg_left (orbit_slot_prod_le x i (hv n)) hC)
  have hQ (n : ℕ) : |Q n| ≤ M := (h j (z n)).1.trans
    (mul_le_mul_of_nonneg_left (orbit_slot_prod_le x i (hv n)) hC)
  have hm (n : ℕ) : AEStronglyMeasurable (g n) volume := by
    have hI : AEStronglyMeasurable (I n) volume :=
      Finset.aestronglyMeasurable_fun_sum _ fun t _ =>
        orbit_inner_pair_measurable t (ℓ n) (screen_valid x) (screen_valid x)
    exact (hI.mul (orbit_planes_measurable c j (hl n) (z n)).aestronglyMeasurable).sub
      aestronglyMeasurable_const
  have hb (n : ℕ) (p : Space3) : |g n p| ≤ 2 * ‖x‖ * ‖x‖ * M + |A| * M := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_mul]
    exact add_le_add (mul_le_mul (orbit_inner_sum_screen_bound j (hl n) x x p)
      (hP n p) (abs_nonneg _) (by positivity)) (mul_le_mul_of_nonneg_left (hQ n) (abs_nonneg _))
  have ht (p : Space3) : Tendsto (fun n => g n p) atTop (𝓝 0) := by
    have hI : Tendsto (fun n => I n p - A) atTop (𝓝 0) := by
      simpa only [A,sub_self] using (orbit_inner_diag_limit j p x hℓ).sub_const A
    have hB : IsBoundedUnder (· ≤ ·) atTop (fun n => ‖P n p‖) :=
      isBoundedUnder_of ⟨M,fun n => by rw [Real.norm_eq_abs]; exact hP n p⟩
    have hR := (orbit_projected_limit c j p x i hl hℓ v hv).const_mul A
    have hS := (hI.zero_mul_isBoundedUnder_le hB).add hR
    rw [mul_zero,add_zero] at hS
    exact hS.congr' (.of_forall fun n => by dsimp only [g,P,Q,z]; ring)
  have hErr := orbit_outer_average_error j x (fun _ => x) (fun _ => le_rfl) g hm hb ht
  refine hErr.congr' (.of_forall fun n => ?_)
  let O := orbitOuterSum j (frameRep x) (frameRep x)
  have hO := orbit_outer_sum_integrable j (screen_valid x) (screen_valid x)
  have he (p : Space3) : O p * g n p =
      orbitMixedDensity c j (hl n) (fun _ => x) (z n) p - O p * (A * Q n) := by
    rw [orbitMixedDensity,orbit_pairs_apply]
    dsimp only [g]
    rw [mul_sub,← mul_assoc]
    rfl
  have hInt := ((orbit_mixed_integral c).choose_spec.2 j (hl n) (fun _ => x) (z n)).1
  change (∫ p, O p * g n p) = orbitAnchorForm c j (hl n) (fun _ => x) (z n) - A^2 * Q n
  rw [integral_congr_ae (ae_of_all _ he),integral_sub hInt (hO.mul_const _),
    integral_mul_const,orbit_anchor_form_apply]
  dsimp only [O,A]
  rw [orbit_outer_polar,pow_two,mul_assoc]

end QG.Scalar.Dynamics.Einstein
