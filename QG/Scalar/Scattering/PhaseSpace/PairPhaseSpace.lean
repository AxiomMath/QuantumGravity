import QG.Scalar.Scattering.SoftLimits.Packets.SoftBoost
import QG.Scalar.Scattering.PhaseSpace.Submersion
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-! The radial change of coordinates for the two-body massless shell. -/

noncomputable section
open MeasureTheory Set
open scoped InnerProductSpace ENNReal
namespace QG.Scalar.Scattering
open ScalarModel

/-- Magnitude of the first momentum at a specified total and direction. -/
def pairRadius (P : Four) (n : Angle) : ℝ :=
  (P.1 ^ 2 - ‖P.2‖ ^ 2) / (2 * (P.1 - ⟪P.2, n.val⟫_ℝ))

def pairAtTotal (P : Four) (n : Angle) : Shell 2 :=
  ![pairRadius P n • n.val, P.2 - pairRadius P n • n.val]

private theorem norm_angle (n : Angle) : ‖n.val‖ = 1 := by
  simpa only [Metric.mem_sphere, dist_zero_right] using n.property

theorem pair_energy_gap_pos {P : Four} (hP : ‖P.2‖ < P.1) (n : Angle) :
    0 < P.1 - ⟪P.2, n.val⟫_ℝ := by
  have h := real_inner_le_norm P.2 n.val
  rw [norm_angle n, mul_one] at h
  exact sub_pos.mpr (h.trans_lt hP)

theorem pairRadius_pos {P : Four} (hP : ‖P.2‖ < P.1) (n : Angle) :
    0 < pairRadius P n := by
  have hm := invariantMass_pos_of_future P hP
  rw [pairRadius, ← invariantMass_sq_of_future P hP]
  exact div_pos (sq_pos_of_pos hm) (mul_pos (by norm_num) (pair_energy_gap_pos hP n))

theorem pairRadius_lt {P : Four} (hP : ‖P.2‖ < P.1) (n : Angle) :
    pairRadius P n < P.1 := by
  have h := abs_real_inner_le_norm P.2 n.val
  rw [norm_angle n, mul_one] at h
  have hs : ⟪P.2, n.val⟫_ℝ ^ 2 ≤ ‖P.2‖ ^ 2 := (sq_le_sq' (abs_le.mp h).1 (abs_le.mp h).2)
  rw [pairRadius, div_lt_iff₀ (mul_pos (by norm_num) (pair_energy_gap_pos hP n))]
  nlinarith [sq_pos_of_pos (pair_energy_gap_pos hP n)]

theorem pairAtTotal_energies {P : Four} (hP : ‖P.2‖ < P.1) (n : Angle) :
    ‖pairAtTotal P n 0‖ = pairRadius P n ∧
      ‖pairAtTotal P n 1‖ = P.1 - pairRadius P n := by
  let r := pairRadius P n
  have hr : 0 < r := pairRadius_pos hP n
  have hgap : 0 < P.1 - r := sub_pos.mpr (pairRadius_lt hP n)
  have hden : 2 * (P.1 - ⟪P.2, n.val⟫_ℝ) * r = P.1 ^ 2 - ‖P.2‖ ^ 2 := by
    dsimp only [r, pairRadius]
    rw [mul_div_cancel₀ _ (mul_pos (by norm_num) (pair_energy_gap_pos hP n)).ne']
  constructor
  · change ‖r • n.val‖ = r
    rw [norm_smul, norm_angle n, mul_one, Real.norm_of_nonneg hr.le]
  · change ‖P.2 - r • n.val‖ = P.1 - r
    apply (sq_eq_sq₀ (norm_nonneg _) hgap.le).mp
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm_angle n,
      one_pow, mul_one, real_inner_smul_right]
    nlinarith only [hden]

theorem total_pairAtTotal {P : Four} (hP : ‖P.2‖ < P.1) (n : Angle) :
    total (pairAtTotal P n) = P := by
  obtain ⟨ha, hb⟩ := pairAtTotal_energies hP n
  apply Prod.ext
  · simp [total, Fin.sum_univ_two, nullVec, ha, hb]
  · simp [total, Fin.sum_univ_two, nullVec, pairAtTotal, add_sub_cancel]

theorem pairRadius_unique {P : Four} (hP : ‖P.2‖ < P.1) (n : Angle) {r : ℝ}
    (hr : r + ‖P.2 - r • n.val‖ = P.1) : r = pairRadius P n := by
  have h := congrArg (· ^ 2) (eq_sub_of_add_eq' hr)
  rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm_angle n,
    one_pow, mul_one, real_inner_smul_right] at h
  rw [pairRadius, eq_div_iff (mul_pos (by norm_num) (pair_energy_gap_pos hP n)).ne']
  nlinarith only [h]

theorem pairAtTotal_at_rest (m : ℝ) (hm : 0 < m) (n : Angle) :
    pairAtTotal (m, 0) n = opposite m n.val := by
  have h : pairRadius (m, 0) n = m / 2 := by
    simp only [pairRadius, norm_zero, zero_pow (by decide : 2 ≠ 0), sub_zero, inner_zero_left]
    field_simp
  simp [pairAtTotal, opposite, h, neg_div, neg_smul]

/-- Positive radial Jacobian on the future timelike part of the shell. -/
theorem hasDerivAt_pairEnergy {P : Four} (hP : ‖P.2‖ < P.1) (n : Angle) :
    HasDerivAt (fun r : ℝ => r + ‖P.2 - r • n.val‖)
      ((P.1 - ⟪P.2, n.val⟫_ℝ) / (P.1 - pairRadius P n)) (pairRadius P n) := by
  let r := pairRadius P n
  let q := P.2 - r • n.val
  have hq : ‖q‖ = P.1 - r := (pairAtTotal_energies hP n).2
  have hq₀ : 0 < P.1 - r := sub_pos.mpr (pairRadius_lt hP n)
  have hqn : q ≠ 0 := norm_pos_iff.mp (hq₀.trans_eq hq.symm)
  have hmap : HasDerivAt (fun x : ℝ => P.2 - x • n.val) (-n.val) r := by
    simpa only [Pi.sub_def, id_eq, zero_sub, one_smul] using
      (hasDerivAt_const r P.2).sub ((hasDerivAt_id r).smul_const n.val)
  have hn := (hasFDerivAt_norm_direction hqn).comp_hasDerivAt r hmap
  have ht := (hasDerivAt_id r).add hn
  have hcoeff : 1 + innerSL ℝ (unitDirection q) (-n.val) =
      (P.1 - ⟪P.2, n.val⟫_ℝ) / (P.1 - r) := by
    simp only [innerSL_apply_apply, unitDirection, hq, real_inner_smul_left, inner_neg_right,
      q, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, norm_angle n,
      one_pow, mul_one]
    field_simp
    ring
  rwa [hcoeff] at ht

/-- The radial Jacobian converts the two leg weights into the sphere density.
The factor independent of the total at rest is exactly the one in `phaseTwo`. -/
theorem pair_shell_density {P : Four} (hP : ‖P.2‖ < P.1) (n : Angle) :
    (2 * Real.pi)^4 * onShell (pairAtTotal P n) * pairRadius P n ^ 2 /
        ((P.1 - ⟪P.2, n.val⟫_ℝ) / (P.1 - pairRadius P n)) =
      (32 * Real.pi ^ 2)⁻¹ * ((P.1 ^ 2 - ‖P.2‖ ^ 2) / (P.1 - ⟪P.2, n.val⟫_ℝ)^2) := by
  have hgap := pair_energy_gap_pos hP n
  have hr := pairRadius_pos hP n
  have hr' := sub_pos.mpr (pairRadius_lt hP n)
  rw [onShell, Fin.prod_univ_two, legMeasure, legMeasure, (pairAtTotal_energies hP n).1,
    (pairAtTotal_energies hP n).2]
  field_simp [Real.pi_ne_zero, hgap.ne', hr.ne', hr'.ne']
  have hid : 2 * (P.1 - ⟪P.2, n.val⟫_ℝ) * pairRadius P n =
      P.1 ^ 2 - ‖P.2‖ ^ 2 := by rw [pairRadius, mul_div_cancel₀ _ (by positivity : 2 * (P.1 - ⟪P.2, n.val⟫_ℝ) ≠ 0)]
  rw [← hid]
  ring

set_option maxHeartbeats 600000 in
/-- The pushforward along the first leg's radius at fixed spatial total and
direction. The equality includes the full two-leg spectral weight. -/
theorem lintegral_pair_radial (v : Space3) (n : Angle) (F : Shell 2 → ℝ≥0∞) :
    let p := fun r : ℝ => (![r • n.val, v - r • n.val] : Shell 2)
    let energy := fun r : ℝ => r + ‖v - r • n.val‖
    (∫⁻ r in {r | 0 < r ∧ ‖v‖ < energy r},
        ENNReal.ofReal ((2 * Real.pi)^4 * onShell (p r) * r^2) * F (p r)) =
      ∫⁻ E in Ioi ‖v‖, ENNReal.ofReal ((32 * Real.pi ^ 2)⁻¹ *
        ((E^2 - ‖v‖^2) / (E - ⟪v, n.val⟫_ℝ)^2)) * F (pairAtTotal (E, v) n) := by
  intro p energy
  let S := {r : ℝ | 0 < r ∧ ‖v‖ < energy r}
  have hs : MeasurableSet S := by
    change MeasurableSet (Ioi 0 ∩ energy ⁻¹' Ioi ‖v‖)
    refine measurableSet_Ioi.inter (measurableSet_Ioi.preimage ?_)
    fun_prop
  have hi : InjOn energy S := by
    intro r hr s hs he
    have hP : ‖v‖ < energy r := hr.2
    exact (pairRadius_unique (P := (energy r, v)) hP n rfl).trans
      (pairRadius_unique (P := (energy r, v)) hP n he.symm).symm
  have him : energy '' S = Ioi ‖v‖ := by
    ext E
    refine ⟨?_, fun hE => ?_⟩
    · rintro ⟨r, hr, rfl⟩
      exact hr.2
    have hP : ‖v‖ < (E, v).1 := hE
    let r := pairRadius (E, v) n
    have heq : energy r = E := by
      have h₂ := (pairAtTotal_energies (P := (E, v)) hP n).2
      change ‖v - r • n.val‖ = E - r at h₂
      change r + ‖v - r • n.val‖ = E
      linarith only [h₂]
    refine ⟨r, ⟨pairRadius_pos (P := (E, v)) hP n, ?_⟩, heq⟩
    rw [heq]
    exact hE
  let D (r : ℝ) := (energy r - ⟪v, n.val⟫_ℝ) / (energy r - r)
  have hroot (r : ℝ) (hr : r ∈ S) : pairRadius (energy r, v) n = r :=
    (pairRadius_unique (P := (energy r, v)) hr.2 n rfl).symm
  have hD (r : ℝ) (hr : r ∈ S) : HasDerivWithinAt energy (D r) S r := by
    have h := hasDerivAt_pairEnergy (P := (energy r, v)) hr.2 n
    rw [hroot r hr] at h
    exact h.hasDerivWithinAt
  change (∫⁻ r in S, ENNReal.ofReal ((2 * Real.pi)^4 * onShell (p r) * r^2) * F (p r)) =
    ∫⁻ E in Ioi ‖v‖, ENNReal.ofReal ((32 * Real.pi ^ 2)⁻¹ *
      ((E^2 - ‖v‖^2) / (E - ⟪v, n.val⟫_ℝ)^2)) * F (pairAtTotal (E, v) n)
  rw [← him, lintegral_image_eq_lintegral_abs_deriv_mul hs hD hi]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem hs] with r hr
  have hgap := pair_energy_gap_pos (P := (energy r, v)) hr.2 n
  have hr' := pairRadius_lt (P := (energy r, v)) hr.2 n
  rw [hroot r hr] at hr'
  have hpos : 0 < D r := div_pos hgap (sub_pos.mpr hr')
  have hdens := pair_shell_density (P := (energy r, v)) hr.2 n
  rw [hroot r hr] at hdens
  have he : pairAtTotal (energy r, v) n = p r := by
    unfold pairAtTotal
    rw [hroot r hr]
  rw [he, ← hdens, abs_of_pos hpos, ← mul_assoc, ← ENNReal.ofReal_mul hpos.le]
  congr 2
  change _ = D r * (_ / D r)
  rw [mul_div_cancel₀ _ hpos.ne']
  rw [he]

end QG.Scalar.Scattering
