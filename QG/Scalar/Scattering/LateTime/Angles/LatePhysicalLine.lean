import QG.Scalar.Scattering.LateTime.Angles.LateDensityLine
import QG.Scalar.Scattering.LateTime.Angles.LateLineIntegral

/-! Transfer the rest-frame leg margin to every output log-mass
line under the same physical energy bound as the incident wave. -/

noncomputable section
open Set
open scoped InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass

open private late_shell_energy_sq late_shell_leg_norm from QG.Scalar.Scattering.LateTime.Groups.LateShellJet
open private total_le_freeTotal_append from QG.Scalar.Scattering.LowerClock.LiftIntegrability

variable {c : Constants} {m n : ℕ} {E μ D : ℝ} {ϑ : Cutoff}

theorem late_density_energy {U : Sector (2+m+n)} (h : LateWaveJet c U E μ D)
    {i : Spins (2+m+n)} {k : Shell n} {v : Space3} {q : Shell (2+m)}
    (hq : total q = (1,0)) {y : ℝ} (hn : lateDensityLine c ϑ U i k v q y ≠ 0) :
    (momentumAt ϑ v y).1 ≤ E ∧ massAt ϑ y ≤ E := by
  let p := shellAt q (massAt ϑ y) (momentumAt ϑ v y)
  have hu : U (Fin.append (c.hbar⁻¹ • p) k) ≠ 0 := by
    intro he
    exact right_ne_zero_of_mul hn (congrFun he i)
  have ht := (total_le_freeTotal_append p k).trans (h.support _ hu).2.1
  rw [show total p = _ from total_shellAt_momentumAt ϑ q hq v y] at ht
  refine ⟨ht,?_⟩
  rw [← invariantMass_momentumAt ϑ v y]
  exact (mass_le_lab_energy (momentumAt ϑ v y) (momentumAt_future ϑ v y)).trans ht

theorem late_shell_floor (ϑ : Cutoff) (v : Space3) (y : ℝ)
    (he : (momentumAt ϑ v y).1 ≤ 1) (p : Shell m) (i : Fin m) :
    massAt ϑ y / 2 * ‖(massAt ϑ y • p : Shell m) i‖ ≤
      ‖shellAt p (massAt ϑ y) (momentumAt ϑ v y) i‖ := by
  let E := (momentumAt ϑ v y).1
  have hv : ‖v‖ < E := momentumAt_future ϑ v y
  have h₂ : E + ‖v‖ ≤ 2 := by linarith only [hv,show E ≤ 1 from he]
  have hs : massAt ϑ y ^ 2 / 2 ≤ E - ‖v‖ := by
    have hsq : E^2 = ‖v‖^2 + massAt ϑ y^2 := late_shell_energy_sq ϑ v y
    nlinarith only [hsq,mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr hv.le)]
  rw [Pi.smul_apply,norm_smul,Real.norm_of_nonneg (massAt_pos ϑ y).le,late_shell_leg_norm]
  change _ ≤ E * ‖p i‖ + _
  linarith only [mul_le_mul_of_nonneg_right hs (norm_nonneg (p i)),
    neg_le_of_abs_le (abs_real_inner_le_norm v (p i))]

theorem late_output_floor_le {κ δ : ℝ} (hk : κ ∈ Ioc (0 : ℝ) 1)
    (hδ : δ ∈ Ioc (0 : ℝ) 1) : κ * δ^9 ≤ δ := by
  have h := pow_le_pow_of_le_one hδ.1.le hδ.2 (show 1 ≤ (9 : ℕ) by decide)
  rw [pow_one] at h
  exact (mul_le_of_le_one_left (pow_nonneg hδ.1.le _) hk.2).trans h

end QG.Scalar.Scattering
