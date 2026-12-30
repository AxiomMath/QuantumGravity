import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationProjectedBound

/-! Uniform continuity of the tested projected cubic on bounded sets. -/

noncomputable section

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Fields

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

local notation "E" => (screenSpace : Type)

/-- The two varying arguments of the projected cubic give a uniform local
Lipschitz bound for its test in the third slot. -/
theorem orbit_projected_equicontinuous (c : Constants) :
    ∃ C ≥ (0 : ℝ), ∀ (j : ℕ) (x y v : E),
      |3 * orbitProjected c j (orbitSlot x 2 v) - 3 * orbitProjected c j (orbitSlot y 2 v)| ≤
        C * (‖x‖ + ‖y‖) * ‖x-y‖ * ‖v‖ := by
  obtain ⟨A, hA, hBound⟩ := orbit_plane_uniform c
  refine ⟨3*A, by positivity, fun j x y v => ?_⟩
  let P := orbitProjected c j
  let T (a b : E) : Fin 3 → E := ![a, b, v]
  have hSlot (a : E) : orbitSlot a 2 v = T a a := by
    funext k
    fin_cases k <;> simp [orbitSlot, T]
  have hUpdate₀ (a b d : E) : Function.update (T a b) 0 d = T d b := by
    funext k
    fin_cases k <;> simp [T]
  have hUpdate₁ (a b d : E) : Function.update (T a b) 1 d = T a d := by
    funext k
    fin_cases k <;> simp [T]
  have h₀ := P.map_update_sub (T y x) 0 x y
  have h₁ := P.map_update_sub (T y y) 1 x y
  simp only [hUpdate₀] at h₀
  simp only [hUpdate₁] at h₁
  have hDiff : P (T x x) - P (T y y) = P (T (x-y) x) + P (T y (x-y)) := by
    rw [h₀, h₁]
    ring
  have hTest (a b : E) : |P (T a b)| ≤ A * ‖a‖ * ‖b‖ * ‖v‖ := by
    have h := (hBound j (T a b)).1
    rw [Fin.prod_univ_three] at h
    change |P (T a b)| ≤ A * (‖a‖ * ‖b‖ * ‖v‖) at h
    exact h.trans_eq (by ring)
  change |3 * P (orbitSlot x 2 v) - 3 * P (orbitSlot y 2 v)| ≤ _
  simp only [hSlot, ← mul_sub, hDiff, abs_mul,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]
  calc
    _ ≤ 3 * (|P (T (x-y) x)| + |P (T y (x-y))|) :=
      mul_le_mul_of_nonneg_left (abs_add_le _ _) (by norm_num)
    _ ≤ 3 * (A * ‖x-y‖ * ‖x‖ * ‖v‖ + A * ‖y‖ * ‖x-y‖ * ‖v‖) :=
      mul_le_mul_of_nonneg_left (add_le_add (hTest (x-y) x) (hTest y (x-y))) (by norm_num)
    _ = _ := by ring

theorem orbit_projected_slot_zero (c : Constants) (j : ℕ) (v : E) :
    orbitProjected c j (orbitSlot 0 2 v) = 0 := by
  apply (orbitProjected c j).map_coord_zero 0
  simp [orbitSlot]

end QG.Scalar.Dynamics.Einstein
