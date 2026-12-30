import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationPairAverage
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationPairLimit
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationProjectedLimit
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationThinPairSlots
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationPolynomial

/-! Fixed-stage width limits with an open pair slot in the anchor integral. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Scattering.ParticleCalibration
open private orbit_inner_limit_of_bound from QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationPairLimit

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000

local notation "E" => (screenSpace : Type)

private theorem orbit_inner_sum_screen_bound (j : ℕ) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (x y : E) (p : Space3) :
    |∑ t : Index j, orbitInnerPair t ℓ (frameRep x) (frameRep y) p| ≤ 2 * ‖x‖ * ‖y‖ := by
  have hPair : orbitPairWeight j x y ≤ ‖x‖ * ‖y‖ :=
    (orbit_pair_weight_le j x y).trans (mul_le_mul (orbit_taper_norm_le j 0 x)
      (orbit_taper_norm_le j 0 y) (orbit_taper_norm_nonneg j 0 y) (norm_nonneg x))
  calc
    _ ≤ 2 * orbitPairWeight j x y := by
      rw [orbitPairWeight, orbitPairCost, Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ => ?_)
      rw [← mul_assoc]
      exact orbit_inner_pair_bound t hℓ (screen_valid x) (screen_valid y) p
    _ ≤ 2 * (‖x‖ * ‖y‖) := mul_le_mul_of_nonneg_left hPair (by norm_num)
    _ = _ := (mul_assoc _ _ _).symm

private theorem orbit_anchor_pair_limit_of_bound (c : Constants) (j : ℕ) (x : E) (i : Fin 4)
    {ℓ : ℕ → ℝ} (hl : ∀ n, 0 < ℓ n) (hℓ : Tendsto ℓ atTop atTop)
    (v : ℕ → E) {R₀ : ℝ} (hv : ∀ n, ‖v n‖ ≤ R₀) :
    Tendsto (fun n => orbitAnchorForm c j (hl n) (orbitSlot x i (v n)) (fun _ => x) -
      orbitTaperForm j 0 x (v n) * orbitTaperForm j 0 x x * orbitProjected c j (fun _ => x))
      atTop (𝓝 0) := by
  let R := max ‖x‖ R₀
  have hR : 0 ≤ R := (norm_nonneg x).trans (le_max_left _ _)
  let w (n : ℕ) := if i.val < 2 then v n else x
  let u (n : ℕ) := if i.val < 2 then x else v n
  have hw (n : ℕ) : ‖w n‖ ≤ R := by
    dsimp only [w]
    split
    · exact (hv n).trans (le_max_right _ _)
    · exact le_max_left _ _
  have hu (n : ℕ) : ‖u n‖ ≤ R := by
    dsimp only [u]
    split
    · exact le_max_left _ _
    · exact (hv n).trans (le_max_right _ _)
  let X : Fin 3 → E := fun _ => x
  let O (n : ℕ) := orbitOuterSum j (frameRep (w n)) (frameRep x)
  let I (n : ℕ) (p : Space3) := ∑ t : Index j, orbitInnerPair t (ℓ n) (frameRep x) (frameRep (u n)) p
  let P (n : ℕ) (p : Space3) := orbitPlanes c j (hl n) p X
  let a (n : ℕ) := orbitTaperForm j 0 x (u n)
  let P₀ := orbitProjected c j X
  let e (n : ℕ) (p : Space3) := I n p * P n p - a n * P₀
  obtain ⟨C, hC, hPlane⟩ := orbit_plane_triple_bound c
  let M := C * orbitPlaneCost j X
  let J := 2 * ‖x‖ * R
  have hP (n : ℕ) (p : Space3) : |P n p| ≤ M := by
    dsimp only [P]
    rw [orbit_planes_apply]
    exact hPlane j (hl n) p _ (fun _ => screen_valid x)
  have hI (n : ℕ) (p : Space3) : |I n p| ≤ J := by
    refine (orbit_inner_sum_screen_bound j (hl n) x (u n) p).trans ?_
    exact mul_le_mul_of_nonneg_left (hu n) (by positivity)
  have hMeas (n : ℕ) : AEStronglyMeasurable (e n) volume := by
    have hIM : AEStronglyMeasurable (I n) volume := Finset.aestronglyMeasurable_fun_sum _ fun t _ =>
      orbit_inner_pair_measurable t (ℓ n) (screen_valid x) (screen_valid (u n))
    exact (hIM.mul (orbit_planes_measurable c j (hl n) X).aestronglyMeasurable).sub
      aestronglyMeasurable_const
  have hBound (n : ℕ) (p : Space3) : |e n p| ≤ J * M + (‖x‖ * R) * |P₀| := by
    have hA : |a n| ≤ ‖x‖ * R := (orbit_taper_form_screen_bound j 0 x (u n)).trans
      (mul_le_mul_of_nonneg_left (hu n) (norm_nonneg x))
    have hJ : 0 ≤ J := by dsimp only [J]; positivity
    calc
      _ ≤ |I n p * P n p| + |a n * P₀| := abs_sub _ _
      _ ≤ _ := by
        rw [abs_mul, abs_mul]
        exact add_le_add (mul_le_mul (hI n p) (hP n p) (abs_nonneg _) hJ)
          (mul_le_mul_of_nonneg_right hA (abs_nonneg _))
  have hLim (p : Space3) : Tendsto (fun n => e n p) atTop (𝓝 0) := by
    have hLeft : Tendsto (fun n => I n p - a n) atTop (𝓝 0) :=
      orbit_inner_limit_of_bound j p x hℓ u hR hu
    have hRight : Tendsto (fun n => P n p - P₀) atTop (𝓝 0) := by
      simpa only [P₀, X, sub_self] using (orbit_projected_diag_limit c j p x hl hℓ).sub_const P₀
    have hSmall : Tendsto (fun n => J * ‖P n p - P₀‖) atTop (𝓝 0) := by
      simpa only [norm_zero, mul_zero] using hRight.norm.const_mul J
    have hProduct : Tendsto (fun n => I n p * (P n p - P₀)) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun n => ?_) hSmall
      rw [norm_mul, Real.norm_eq_abs (I n p)]
      exact mul_le_mul_of_nonneg_right (hI n p) (norm_nonneg _)
    have hSum : Tendsto (fun n => I n p * (P n p - P₀) + (I n p - a n) * P₀) atTop (𝓝 0) := by
      simpa only [zero_mul, add_zero] using hProduct.add (hLeft.mul_const P₀)
    exact hSum.congr' (Eventually.of_forall fun n => by dsimp only [e]; ring)
  have hErr := orbit_outer_average_error j x w hw e hMeas hBound hLim
  have hPair (n : ℕ) (p : Space3) : orbitPairs j (hl n) p (orbitSlot x i (v n)) = O n p * I n p := by
    have hRep : orbitPoint (screen_valid (v n)) = v n := Subtype.ext (screen_rep (v n))
    rw [← congrArg (orbitSlot x i) hRep, orbit_pair_slot_apply j (hl n) p x i (screen_valid (v n))]
    by_cases hi : i.val < 2
    · simp only [O, I, u, w, ite_eq_left hi]
    · simp only [O, I, u, w, ite_eq_right hi]
      exact congrArg (orbitOuterSum j (frameRep x) (frameRep x) p * ·)
        (Finset.sum_congr rfl fun t _ => orbit_inner_pair_symm t (ℓ n) (frameRep (v n)) (frameRep x) p)
  have hMix (n : ℕ) (p : Space3) :
      orbitMixedDensity c j (hl n) (orbitSlot x i (v n)) X p = O n p * (I n p * P n p) := by
    rw [orbitMixedDensity, hPair, mul_assoc]
  refine hErr.congr' (Eventually.of_forall fun n => ?_)
  have hDensity := ((orbit_mixed_integral c).choose_spec.2 j (hl n) (orbitSlot x i (v n)) X).1
  have hProd : Integrable (fun p => O n p * (I n p * P n p)) := hDensity.congr (ae_of_all _ (hMix n))
  have hOuter := orbit_outer_sum_integrable j (screen_valid (w n)) (screen_valid x)
  calc
    _ = ∫ p, O n p * (I n p * P n p) - O n p * (a n * P₀) :=
      integral_congr_ae (ae_of_all _ fun p => by dsimp only [e]; rw [mul_sub])
    _ = (∫ p, O n p * (I n p * P n p)) - ∫ p, O n p * (a n * P₀) :=
      integral_sub hProd (hOuter.mul_const _)
    _ = orbitAnchorForm c j (hl n) (orbitSlot x i (v n)) X -
        orbitTaperForm j 0 x (w n) * (a n * P₀) := by
      rw [orbit_anchor_form_apply, integral_congr_ae (ae_of_all _ (hMix n)), integral_mul_const]
      change _ - (∫ p, orbitOuterSum j (frameRep (w n)) (frameRep x) p) * (a n * P₀) = _
      rw [orbit_outer_polar, orbit_taper_form_symm j 0 (w n) x]
    _ = _ := by
      by_cases hi : i.val < 2
      · simp only [w, u, a, ite_eq_left hi, mul_assoc, P₀, X]
      · simp only [w, u, a, ite_eq_right hi, P₀, X]
        ring

/-- The anchor integral converges at fixed stage with one moving input in
either of the two pairs and the remaining six inputs fixed. -/
theorem orbit_anchor_pair_limit (c : Constants) (j : ℕ) (x : E) (i : Fin 4)
    {ℓ : ℕ → ℝ} (hl : ∀ n, 0 < ℓ n) (hℓ : Tendsto ℓ atTop atTop)
    (v : ℕ → E) (hv : ∀ n, ‖v n‖ ≤ 1) :
    Tendsto (fun n => orbitAnchorForm c j (hl n) (orbitSlot x i (v n)) (fun _ => x) -
      orbitTaperForm j 0 x (v n) * orbitTaperForm j 0 x x * orbitProjected c j (fun _ => x))
      atTop (𝓝 0) :=
  orbit_anchor_pair_limit_of_bound c j x i hl hℓ v hv

/-- On the fixed diagonal the two pair masses multiply the projected cubic. -/
theorem orbit_anchor_diag_limit (c : Constants) (j : ℕ) (x : E)
    {ℓ : ℕ → ℝ} (hl : ∀ n, 0 < ℓ n) (hℓ : Tendsto ℓ atTop atTop) :
    Tendsto (fun n => orbitAnchorForm c j (hl n) (fun _ => x) (fun _ => x)) atTop
      (𝓝 (orbitTaperForm j 0 x x ^ 2 * orbitProjected c j (fun _ => x))) := by
  have h := orbit_anchor_pair_limit_of_bound c j x 0 hl hℓ (fun _ => x) (fun _ => le_rfl)
  simpa only [orbitSlot, Function.update_eq_self, sub_add_cancel, zero_add, pow_two] using
    h.add_const (orbitTaperForm j 0 x x * orbitTaperForm j 0 x x * orbitProjected c j (fun _ => x))

end QG.Scalar.Dynamics.Einstein
