import QG.Scalar.Measurements.Stations.QuantumFields.StationWickPull

/-! The uncut-minus-high cubic uses only a logarithmically growing momentum box. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Boson QG.Scalar.Laboratory

open private resetShell_radius from QG.Scalar.Laboratory.Resets.ResetShellIntegral
open private resetLog_cube from QG.Scalar.Laboratory.Resets.ResetComovingSymbol
open private stationWickPull_energyMeasurable stationWickPull_energyEven from
  QG.Scalar.Measurements.Stations.QuantumFields.StationWickPull

set_option autoImplicit false
set_option maxHeartbeats 750000
set_option synthInstance.maxSize 512

/-- One low leg confines every leg of a comoving shell on the support of the cut. -/
theorem stationWickSupport_shell {h R : ℝ} (hh : 0 < h) (hR : 1 ≤ R) :
    ∃ M > (0 : ℝ), ∀ {L : ℝ}, 1 ≤ L → ∀ (k : Shell 3) (cut : ShearCut),
      cut.weight (fun i => L⁻¹ • k i) ≠ 0 → ∀ i : Fin 3, h * ‖k i‖ ≤ R →
      ∀ j : Fin 3, h * ‖k j‖ ≤ M * (1 + Real.log (2 + 2 * L)) ^ 2 := by
  let C := 33 * (1 + (R / h) ^ 2)
  have hC : 0 < C := mul_pos (by norm_num)
    (add_pos zero_lt_one (pow_pos (div_pos (zero_lt_one.trans_le hR) hh) 2))
  refine ⟨2 * h * Real.sqrt C, by positivity, ?_⟩
  intro L hL k cut hk i hi j
  have hL' : 0 < L := zero_lt_one.trans_le hL
  let a := ‖k i‖
  let z := Real.log (2 + 2 * L / a)
  let w := 1 + Real.log (2 + 2 * L)
  have ha : 0 < a := by
    apply norm_pos_iff.mpr
    intro he
    apply (weight_small cut _ hk).2 i
    simp [he]
  have hBound : a ≤ R / h := (le_div_iff₀ hh).mpr (by simpa only [a, mul_comm] using hi)
  have hNorm (j : Fin 3) : ‖L⁻¹ • k j‖ = ‖k j‖ / L := by
    rw [norm_smul_of_nonneg (inv_nonneg.mpr hL'.le), div_eq_inv_mul]
  have hRadius : ‖k j‖ ≤ 2 * (a * Real.sqrt z) := by
    have hr := resetShell_radius cut (fun i => L⁻¹ • k i) hk i j
    simp only [hNorm, div_div_eq_mul_div] at hr
    apply (div_le_div_iff_of_pos_right hL').mp
    dsimp only [a, z]
    rw [mul_div_assoc, ← div_mul_eq_mul_div]
    exact hr
  have hz : 0 ≤ z := Real.log_nonneg (by
    have hd : 0 ≤ 2 * L / a := by positivity
    linarith)
  have hw : 1 ≤ w := le_add_of_nonneg_right (Real.log_nonneg (by linarith))
  have hz₁ : z ≤ 1 + z ^ 3 := by
    by_cases hz' : z ≤ 1
    · exact hz'.trans (le_add_of_nonneg_right (pow_nonneg hz 3))
    · exact (le_self_pow₀ (le_of_not_ge hz') (by decide : 3 ≠ 0)).trans
        (le_add_of_nonneg_left zero_le_one)
  have ha₂ : a ^ 2 ≤ (R / h) ^ 2 := pow_le_pow_left₀ ha.le hBound 2
  have hw₃ : w ^ 3 ≤ w ^ 4 := pow_le_pow_right₀ hw (by decide)
  have hw₄ : 1 ≤ w ^ 4 := one_le_pow₀ hw
  have hSize : a * Real.sqrt z ≤ Real.sqrt C * w ^ 2 := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow, mul_pow, Real.sq_sqrt hz, Real.sq_sqrt hC.le]
    calc
      a ^ 2 * z ≤ a ^ 2 * (1 + z ^ 3) := mul_le_mul_of_nonneg_left hz₁ (sq_nonneg a)
      _ = a ^ 2 + a ^ 2 * z ^ 3 := by ring
      _ ≤ a ^ 2 + 32 * (1 + a ^ 2) * w ^ 3 := add_le_add le_rfl (resetLog_cube ha hL')
      _ ≤ (1 + (R / h) ^ 2) * w ^ 4 + 32 * (1 + (R / h) ^ 2) * w ^ 4 := by
        apply add_le_add
        · exact ha₂.trans ((le_add_of_nonneg_left zero_le_one).trans
            (le_mul_of_one_le_right (by positivity) hw₄))
        · gcongr
      _ = C * (w ^ 2) ^ 2 := by dsimp only [C]; ring
  calc
    h * ‖k j‖ ≤ h * (2 * (a * Real.sqrt z)) := mul_le_mul_of_nonneg_left hRadius hh.le
    _ = (2 * h) * (a * Real.sqrt z) := by ring
    _ ≤ (2 * h) * (Real.sqrt C * w ^ 2) := mul_le_mul_of_nonneg_left hSize (by positivity)
    _ = 2 * h * Real.sqrt C * w ^ 2 := by ring

/-- The complementary projection at the upper energy ceiling. -/
def stationWickSupport_low (c : Constants) (T : ℝ) (u : realFrameSpace) : realFrameSpace :=
  u - faceHighBandWhite (stationWickPull_energyMeasurable c) (stationWickPull_energyEven c) T u

private theorem stationWickSupport_highFirst {c : Constants} (A : Shear c) {L : ℝ}
    (hL : 0 < L) {R T : ℝ}
    (hs : ∀ k : Shell 3, A.cut.weight (fun i => L⁻¹ • k i) ≠ 0 →
      ∀ i : Fin 3, c.hbar * ‖k i‖ ≤ R → ∀ j : Fin 3, c.hbar * ‖k j‖ ≤ T)
    (u v w : realFrameSpace) :
    let Q := faceHighBandWhite (stationWickPull_energyMeasurable c) (stationWickPull_energyEven c)
    (stationWickPull_uncut A hL).A (Q T u) v w = (stationWickPull_high A hL R).A (Q T u) v w := by
  dsimp only
  rw [stationWickPull_uncut_eval, stationWickPull_high_eval]
  dsimp only
  obtain ⟨D, _, hD⟩ := resetPhysicalSymbol_exists c
  obtain ⟨K, _, _, hK, hId⟩ := hD A
  rw [resetComovingTrilinear_eq A hL hId, resetComovingTrilinear_eq A hL hId]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  apply integral_congr_ae
  let Q := faceHighBandWhite (stationWickPull_energyMeasurable c) (stationWickPull_energyEven c)
  let E (s : ℝ) : Set Space3 := {p | s < c.hbar * ‖p‖}
  have hRep (s : ℝ) (x : realFrameSpace) :
      frameRep (Q s x) =ᵐ[volume] (E s).indicator (frameRep x) :=
    faceHighBandWhite_rep (stationWickPull_energyMeasurable c) (stationWickPull_energyEven c) s x
  filter_upwards [plane_leg_congr (hRep T u) 0, plane_leg_congr (hRep R (Q T u)) 0,
    plane_leg_congr (hRep R v) 1, plane_leg_congr (hRep R w) 2] with p h₀ h₁ h₂ h₃
  change frameRep (Q T u) p.1 = (E T).indicator (frameRep u) p.1 at h₀
  change frameRep (Q R (Q T u)) p.1 = (E R).indicator (frameRep (Q T u)) p.1 at h₁
  change frameRep (Q R v) p.2 = (E R).indicator (frameRep v) p.2 at h₂
  change frameRep (Q R w) (-p.1 - p.2) = (E R).indicator (frameRep w) (-p.1 - p.2) at h₃
  let k := planeTriple p
  change spinTriple (a 0) (a 1) (a 2) (fun k => resetComovingSymbol L K k a)
    (frameRep (Q T u)) (frameRep v) (frameRep w) p =
      spinTriple (a 0) (a 1) (a 2) (fun k => resetComovingSymbol L K k a)
        (frameRep (Q R (Q T u))) (frameRep (Q R v)) (frameRep (Q R w)) p
  by_cases hCut : A.cut.weight (fun i => L⁻¹ • k i) = 0
  · have hZero : K (fun i => L⁻¹ • k i) a = 0 := norm_le_zero_iff.mp (by
      simpa only [resetCutRatio, hCut, zero_mul, zero_div, mul_zero] using hK (fun i => L⁻¹ • k i) a)
    simp only [spinTriple, resetComovingSymbol, show planeTriple p = k from rfl,
      hZero, mul_zero, zero_mul]
  by_cases hHead : p.1 ∈ E T
  · have hAll (i : Fin 3) : R < c.hbar * ‖k i‖ := by
      by_contra! hLow
      exact (not_lt_of_ge (hs k hCut i hLow 0)) (show T < c.hbar * ‖k 0‖ from hHead)
    have hp₁ : p.1 ∈ E R := hAll 0
    have hp₂ : p.2 ∈ E R := hAll 1
    have hp₃ : -p.1 - p.2 ∈ E R := hAll 2
    rw [Set.indicator_of_mem hp₁] at h₁
    rw [Set.indicator_of_mem hp₂] at h₂
    rw [Set.indicator_of_mem hp₃] at h₃
    rw [spinTriple, spinTriple, h₁, h₂, h₃]
  · have hz : frameRep (Q T u) p.1 = 0 := h₀.trans (Set.indicator_of_notMem hHead _)
    have hz' : frameRep (Q R (Q T u)) p.1 = 0 := by
      rw [h₁]
      by_cases hp : p.1 ∈ E R
      · exact (Set.indicator_of_mem hp _).trans hz
      · exact Set.indicator_of_notMem hp _
    rw [spinTriple, spinTriple, hz, hz']
    simp only [Pi.zero_apply, mul_zero, zero_mul]

/-- The uncut-minus-high trilinear factors through the same low projection
in each slot, with a ceiling independent of the shear and the input vectors. -/
theorem stationWickSupport_low_trilinear (c : Constants) {R : ℝ} (hR : 1 ≤ R) :
    ∃ M > (0 : ℝ), ∀ (A : Shear c) {L : ℝ} (hL : 1 ≤ L) (u v w : realFrameSpace),
      let low := stationWickSupport_low c (M * (1 + Real.log (2 + 2 * L)) ^ 2)
      let U := stationWickPull_uncut A (zero_lt_one.trans_le hL)
      let V := stationWickPull_high A (zero_lt_one.trans_le hL) R
      U.A u v w - V.A u v w = U.A (low u) (low v) (low w) - V.A (low u) (low v) (low w) := by
  obtain ⟨M, hM, hs⟩ := stationWickSupport_shell c.quantum hR
  refine ⟨M, hM, ?_⟩
  intro A L hL u v w low U V
  let T := M * (1 + Real.log (2 + 2 * L)) ^ 2
  let high := faceHighBandWhite (stationWickPull_energyMeasurable c) (stationWickPull_energyEven c) T
  let F (x y z : realFrameSpace) := U.A x y z - V.A x y z
  have hFirst (x y z : realFrameSpace) : F (high x) y z = 0 :=
    sub_eq_zero.mpr (stationWickSupport_highFirst A (zero_lt_one.trans_le hL)
      (fun k hk => hs hL k A.cut hk) x y z)
  have hSwap₁ (x y z : realFrameSpace) : F x y z = F y x z :=
    congrArg₂ (· - ·) (U.swap₁ x y z) (V.swap₁ x y z)
  have hSwap₂ (x y z : realFrameSpace) : F x y z = F x z y :=
    congrArg₂ (· - ·) (U.swap₂ x y z) (V.swap₂ x y z)
  have hStep (x y z : realFrameSpace) : F (low x) y z = F x y z := by
    calc
      _ = F x y z - F (high x) y z := by
        change U.A (x - high x) y z - V.A (x - high x) y z = _
        simp only [F, map_sub, sub_apply]
        ring
      _ = _ := by rw [hFirst, sub_zero]
  calc
    F u v w = F (low u) v w := (hStep u v w).symm
    _ = F (low u) (low v) w := by
      rw [hSwap₁ (low u) v w, ← hStep v (low u) w, hSwap₁ (low v) (low u) w]
    _ = F (low u) (low v) (low w) := by
      rw [hSwap₂ (low u) (low v) w, hSwap₁ (low u) w (low v), ← hStep w (low u) (low v),
        hSwap₁ (low w) (low u) (low v), hSwap₂ (low u) (low w) (low v)]

end QG.Scalar.Measurements.Stations
