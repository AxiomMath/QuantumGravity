import QG.Scalar.Dynamics.Einstein.Rotations.MiddleLabels
import QG.Scalar.Dynamics.Einstein.Rotations.MiddleSquareTail
import QG.Scalar.Dynamics.Einstein.Opening.OpeningRaw
import QG.Scalar.Dynamics.Radiation.JointGraphs.LargeBroadJointInputs

/-! Rapid approximation by small squared-frequency support on the opening branch. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel ScalarModel.BH Boson Fields Radiation
open Canonical.RadialDelay (Windows)
open Scattering.RadialRegistration (base)
open private opening_frame from QG.Scalar.Dynamics.Einstein.Opening.OpeningRaw

set_option autoImplicit false
set_option synthInstance.maxSize 4096

/-- A small opening label admits a rapid approximation of each displaced joint
column with a strict squared-frequency bound and a constant uniform in the column. -/
theorem MiddleInput.opening_square {L b : ℕ → ℝ} {f : ℕ → Amp}
    (hx : MiddleInput b f) (c : Constants) (W : Windows)
    (hL : Tendsto L atTop atTop) (hb : Tendsto b atTop (𝓝 0))
    {α : ℝ} (hα : 0 < α) (hα' : α ≤ 1)
    (hSmall : ∀ᶠ n in atTop, (b n)^2 ≤ 2 * (W.stage (L n^5) : ℝ)^(-α)) :
    ∃ K > (0 : ℝ), ∀ (v : ℕ → completedHilbert.E),
      JointColumn (completedSectors.jointEnergy c.hbar 1) L v →
      ∀ p > (0 : ℝ), ∀ᶠ n in atTop,
        let u := completedSectors.scaling (L n)
          (completedSectors.displacement (L n • f n) (v n))
        ∃ z : completedHilbert.E, ‖u-z‖ ≤ L n^(-p) ∧
          ∀ m, ∀ᵐ k ∂volume, completedSectors.wave m z k ≠ 0 →
            (∑ i, frequency c (k i)^2) < K * (W.stage (L n^5) : ℝ)^(-α) := by
  let y (n : ℕ) := toEnergy c (f n)
  obtain ⟨hy, _, A, _, hSize⟩ := hx.labels (c := c) hL hb
  let B : ℝ := 1 + 4 * A^2 / c.hbar
  have hB₁ : 1 ≤ B := by
    dsimp only [B]
    exact le_add_of_nonneg_right (div_nonneg (by positivity) c.quantum.le)
  have hLength : 0 < c.length := Real.sqrt_pos_of_pos (mul_pos c.gravity c.quantum)
  refine ⟨c.length^2 * B, mul_pos (sq_pos_of_pos hLength) (zero_lt_one.trans_le hB₁), ?_⟩
  intro v hv p hp
  have hPow : Tendsto (fun n => L n^5) atTop atTop :=
    (tendsto_pow_atTop (by decide : (5 : ℕ) ≠ 0)).comp hL
  have hCut := (broad_joint_inputs c hL hv).square hL hy (p := p + 1) (by linarith)
  filter_upwards [hL.eventually_ge_atTop (1 : ℝ), (W.unbounded.comp hPow).eventually_gt_atTop 0,
    opening_radius_slow W zero_lt_one hL (3/40) (by norm_num),
    hy.smooth, hSize, hSmall, hCut]
    with n hL₁ hStage hSlow hSmooth hSize hSmall hCut
  have hL₀ := zero_lt_one.trans_le hL₁
  let t : ℝ := W.stage (L n^5)
  let J := B * t^(-α)
  have ht : 0 < t := by
    change 0 < W.stage (L n^5) at hStage
    change 0 < (W.stage (L n^5) : ℝ)
    exact_mod_cast hStage
  have hStageBound : t ≤ L n^(3/20 : ℝ) := by
    have hRadius := opening_radius_pos W zero_lt_one (L n)
    rw [abs_of_pos (inv_pos.mpr hRadius), zero_add] at hSlow
    calc
      t ≤ 1 + t := le_add_of_nonneg_left zero_le_one
      _ = ((openingRadius W 1 (L n))⁻¹)^2 := by
        change 1 + t = ((1 / Real.sqrt (1 + t))⁻¹)^2
        rw [one_div, inv_inv, Real.sq_sqrt (by positivity)]
      _ ≤ (L n^(3/40 : ℝ))^2 := pow_le_pow_left₀ (inv_nonneg.mpr hRadius.le) hSlow 2
      _ = _ := by rw [← Real.rpow_mul_natCast hL₀.le]; norm_num
  have hPower : 0 ≤ t^(-α) := Real.rpow_nonneg ht.le _
  have hFloor : L n^(-3/20 : ℝ) ≤ J := calc
    _ = (L n^(3/20 : ℝ))^(-(1 : ℝ)) := by
      rw [← Real.rpow_mul hL₀.le]
      norm_num
    _ ≤ (L n^(3/20 : ℝ))^(-α) := Real.rpow_le_rpow_of_exponent_le
      (Real.one_le_rpow hL₁ (by norm_num)) (neg_le_neg hα')
    _ ≤ t^(-α) := Real.rpow_le_rpow_of_nonpos ht hStageBound (neg_nonpos.mpr hα.le)
    _ ≤ _ := le_mul_of_one_le_left hPower hB₁
  have hNorm₀ : 0 ≤ xNorm 1 (y n) := Real.sqrt_nonneg _
  have hSquared : (xNorm 1 (y n))^2 ≤ (A * b n)^2 :=
    (sq_le_sq₀ hNorm₀ (hNorm₀.trans hSize)).mpr hSize
  have hCentre : responseCoherentSquareCenter (toAmp c (y n)) ≤ J/2 := calc
    _ ≤ (xNorm 1 (y n))^2 / c.hbar := softLabel_squareCenter c (hSmooth.1 1)
    _ ≤ (A * b n)^2 / c.hbar := div_le_div_of_nonneg_right hSquared c.quantum.le
    _ = (A^2 / c.hbar) * (b n)^2 := by rw [mul_pow]; ring
    _ ≤ (A^2 / c.hbar) * (2 * t^(-α)) :=
      mul_le_mul_of_nonneg_left hSmall (div_nonneg (sq_nonneg _) c.quantum.le)
    _ = ((4 * A^2 / c.hbar) * t^(-α))/2 := by ring
    _ ≤ J/2 := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hPower) (by norm_num)
  obtain ⟨z, hz, hSupport⟩ := hCut hFloor hCentre
  let U : Unitary completedHilbert completedHilbert :=
    pulseLabFrame (base c) completedSectors (L n) (L n • toAmp c (toEnergy c (f n)))
  have hU : U = (completedSectors.displacement (L n • f n)).trans
      (completedSectors.scaling (L n)) := opening_frame c (L n) (hx.valid n)
  change ‖U (v n) - z‖ ≤ L n^(-(p + 1)) * L n at hz
  rw [hU, ← Real.rpow_add_one hL₀.ne', show -(p + 1) + 1 = -p by ring] at hz
  refine ⟨z, hz, ?_⟩
  intro m
  filter_upwards [hSupport m] with k hSupport hNonzero
  calc
    (∑ i, frequency c (k i)^2) = c.length^2 * responseSquareObservable.value m k := by
      simp only [frequency, mul_pow, responseSquareObservable, Finset.mul_sum]
    _ < c.length^2 * J := mul_lt_mul_of_pos_left (hSupport hNonzero) (sq_pos_of_pos hLength)
    _ = _ := (mul_assoc _ _ _).symm

end QG.Scalar.Dynamics.Einstein
