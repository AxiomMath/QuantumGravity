import QG.Scalar.Scattering.AnnularFrames.CellAnnularRestAction
import QG.Scalar.Scattering.AnnularFrames.CellAnnularTripleFrame

/-! Uniform support margins for the sorted three-body comparison. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace ENNReal

namespace QG.Scalar.Scattering.AnnularFrame
open ScalarModel Boson Canonical.CellFrame Canonical.LogMass

open private temporal temporal_pos temporal_sq
  from QG.Scalar.Scattering.AnnularFrames.CellAnnularVelocityCoordinates

private theorem temporal_ge_one (u : Space3) : 1 ≤ temporal u := by
  have h := temporal_sq u
  nlinarith [temporal_pos u, sq_nonneg ‖u‖]

/-- A charge with spatial magnitude below a tenth of its energy has total
spatial velocity below one fifth on the unit mass hyperboloid. -/
theorem velocity_norm_lt_of_charge_ratio (u : Space3)
    (hu : ‖u‖ < (velocityFour u).1 / 10) : ‖u‖ < 1/5 := by
  have hpos := temporal_pos u
  change ‖u‖ < temporal u / 10 at hu
  have hs := (sq_lt_sq₀ (norm_nonneg u) (by positivity : 0 ≤ temporal u / 10)).mpr hu
  have ht := temporal_sq u
  nlinarith only [hs, ht, norm_nonneg u]

/-- Lab velocities in the unit ball fall strictly inside the manuscript's
rest-velocity ball when the total charge has spatial-to-energy ratio below 1/10. -/
theorem restVelocity_norm_lt_two (u v : Space3) (hu : ‖u‖ < 1)
    (hv : ‖v‖ < (velocityFour v).1 / 10) :
    ‖velocityAction (inverseBoost (rotationlessBoost v)) u‖ < 2 := by
  have hv₁ := velocity_norm_lt_of_charge_ratio v hv
  have hu₀ : temporal u < 2 := by
    have hs := (sq_lt_sq₀ (norm_nonneg u) (by norm_num : (0:ℝ) ≤ 1)).mpr hu
    nlinarith only [hs, temporal_sq u, temporal_pos u]
  have hv₀ : 1 ≤ temporal v := temporal_ge_one v
  let a := ⟪-v,u⟫_ℝ / (temporal v + 1)
  have ha : |a| ≤ 1 := by
    have hi : |⟪-v,u⟫_ℝ| ≤ ‖v‖ * ‖u‖ := by
      simpa only [norm_neg] using abs_real_inner_le_norm (-v) u
    have hprod : ‖v‖ * ‖u‖ ≤ 1 := calc
      _ ≤ (1/5 : ℝ) * 1 := mul_le_mul hv₁.le hu.le (norm_nonneg u) (by norm_num)
      _ ≤ 1 := by norm_num
    rw [abs_div, abs_of_pos (by linarith : 0 < temporal v + 1)]
    exact (div_le_iff₀ (by linarith : 0 < temporal v + 1)).mpr (by linarith [hi.trans hprod])
  have hform : velocityAction (inverseBoost (rotationlessBoost v)) u = u + (temporal u + a) • (-v) := by
    change (rest (velocityFour v) (velocityFour u)).2 = _
    unfold rest boostTo
    rw [show invariantMass ((velocityFour v).1, -(velocityFour v).2) = 1 from
      (by simpa only [Canonical.CellFrame.velocityFour, norm_neg] using invariantMass_velocityFour (-v))]
    change u + ((temporal u + a) / 1) • (-v) = _
    rw [div_one]
  rw [hform]
  calc
    _ ≤ ‖u‖ + ‖(temporal u + a) • (-v)‖ := norm_add_le _ _
    _ ≤ ‖u‖ + 3 * ‖v‖ := by
      rw [norm_smul, norm_neg, Real.norm_eq_abs]
      gcongr
      calc
        _ ≤ |temporal u| + |a| := abs_add_le _ _
        _ ≤ 3 := by rw [abs_of_pos (temporal_pos u)]; linarith
    _ < 2 := by linarith

/-- A rest leg in the balanced patch retains a uniform fraction of the lab
energy on the charge cone used in the frame comparison. -/
theorem occupationVelocityShell_leg_energy (ϑ : Cutoff) (z : OccupationVelocitySpace 1)
    (hq : ∀ i, (1/5 : ℝ) < ‖z.2.2 i‖)
    (hv : ‖z.2.1‖ < (velocityFour z.2.1).1 / 10) (i : Fin 3) :
    (9/50 : ℝ) * (massAt ϑ z.1 • velocityFour z.2.1).1 <
      ‖occupationVelocityShell ϑ z i‖ := by
  let u := z.2.1
  let q := z.2.2 i
  let m := massAt ϑ z.1
  have hm : 0 < m := massAt_pos ϑ z.1
  have ht := temporal_pos u
  have hq' : (1/5 : ℝ) < ‖q‖ := hq i
  have hv' : ‖u‖ < temporal u / 10 := hv
  have hi : -(‖u‖ * ‖q‖) ≤ ⟪u, q⟫_ℝ := by
    have h := abs_real_inner_le_norm u q
    exact (abs_le.mp h).1
  have hr : (9/10 : ℝ) * temporal u < temporal u - ‖u‖ := by linarith
  rw [occupationVelocityShell_eq_momentumMap]
  change (9/50 : ℝ) * (m * temporal u) < ‖momentumMap (rotationlessBoost u) (m • q)‖
  rw [momentumMap_smul_positive _ hm, norm_smul, Real.norm_of_nonneg hm.le,
    ← momentum_time_eq (rotationlessBoost u) q]
  have he : ((rotationlessBoost u).L (nullVec q)).1 =
      temporal u * ‖q‖ + ⟪u,q⟫_ℝ := by
    change (boostTo (velocityFour u) (nullVec q)).1 = _
    rw [boostTo, invariantMass_velocityFour, div_one]
    rfl
  rw [he]
  have hlow : (9/50 : ℝ) * temporal u < temporal u * ‖q‖ + ⟪u,q⟫_ℝ := calc
    _ = ((9/10 : ℝ) * temporal u) * (1/5) := by ring
    _ < (temporal u - ‖u‖) * ‖q‖ := mul_lt_mul'' hr hq' (by positivity) (by norm_num)
    _ ≤ _ := by linarith [hi]
  simpa only [mul_assoc, mul_left_comm] using mul_lt_mul_of_pos_left hlow hm

/-- On the energy layer `R/3 < E`, the boosted patch puts every leg above
`3R/50`. The bound is uniform in the mass cutoff and annulus widths. -/
theorem occupationVelocityShell_leg_layer (ϑ : Cutoff) (z : OccupationVelocitySpace 1)
    (R : ℝ) (hE : R / 3 < (massAt ϑ z.1 • velocityFour z.2.1).1)
    (hq : z.2.2 ∈ balancedSortedTriplePatch)
    (hv : ‖z.2.1‖ < (velocityFour z.2.1).1 / 10) (i : Fin 3) :
    (3/50 : ℝ) * R < ‖occupationVelocityShell ϑ z i‖ := by
  have h := occupationVelocityShell_leg_energy ϑ z hq.2 hv i
  linarith only [hE, h]

end QG.Scalar.Scattering.AnnularFrame
