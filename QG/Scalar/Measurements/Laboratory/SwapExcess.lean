import QG.Scalar.Measurements.Laboratory.LabelWindow
import QG.Scalar.Measurements.Laboratory.LabelWidth
import QG.Scalar.Integration.Placement.RegisteredJointCut
import QG.Scalar.Fields.Returns.Sharp.SharpVacancyChains
import QG.Scalar.Fields.Occupation.SpatialEnergy
import QG.Scalar.Scattering.RadialRegistration

/-! The laboratory source and target supports exclude a common excess-count region. -/

noncomputable section

open MeasureTheory
open scoped Classical InnerProductSpace

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.BH Boson Canonical
open Scattering.RadialRegistration (base)
open private labelBand_radius_le from QG.Scalar.Laboratory.Controls.LabFrameOccupation

set_option autoImplicit false

/-- One count threshold makes excess-count waves orthogonal to every
laboratory source or target wave. -/
theorem swap_excess (c : Constants) :
    ∃ K ≥ (0 : ℝ), ∀ v, QG.Scalar.Integration.ExcessCount (base c) 1000 K v →
      ∀ (j : ℕ) (u : completedHilbert.E),
        ((2 ≤ j ∧ BodyPlacement.Supported (base c) u
          (fun _ k a => Lab.multiplier c j k a)) ∨
          BodyPlacement.Supported (base c) u (fun n k _ =>
            (n = 5 ∨ n = 6) ∧ baseMass j - 2 ≤ Body.energy c k ∧
              Body.energy c k ≤ baseMass j + 2)) →
        ⟪u, v⟫_ℂ = 0 := by
  have hMass : 0 < c.mass := Real.sqrt_pos_of_pos (div_pos c.quantum c.gravity)
  let scale := 1 + 2 / c.mass
  have hScale : 1 ≤ scale := le_add_of_nonneg_right (div_nonneg (by norm_num) hMass.le)
  have hScaleMass : 2 ≤ scale * c.mass := by
    dsimp only [scale]
    rw [add_mul, one_mul, div_mul_cancel₀ _ hMass.ne']
    exact le_add_of_nonneg_left hMass.le
  refine ⟨scale ^ (1000 : ℕ), pow_nonneg (zero_le_one.trans hScale) _, ?_⟩
  intro v hv j u hu
  have hBase : 4780 ≤ baseMass j := by
    unfold baseMass
    linarith only [QG.Scalar.Laboratory.one_le_carrier j]
  have hSupport : BodyPlacement.Supported (base c) u (fun n k _ =>
      baseMass j / 2 ≤ Body.energy c k ∧ (n : ℝ) ≤ (1 + baseMass j)^1000) := by
    rcases hu with ⟨hj, hu⟩ | hu
    · intro n
      filter_upwards [hu n] with k hk a ha
      have hm := hk a ha
      have hWidth := labelBand_radius_le hj
      obtain ⟨hLower, _, _⟩ := multiplier_window hj hm
      obtain ⟨_, _, _, _, _, hCount, _⟩ := hm
      have hCount' : (n : ℝ) ≤ 40 + (j : ℝ)^2 := by
        exact_mod_cast (show n ≤ 40 + j^2 by simpa only [Nat.add_comm] using hCount)
      exact ⟨by linarith only [hBase, hLower, hWidth], hCount'.trans (labelCount j)⟩
    · intro n
      filter_upwards [hu n] with k hk a ha
      obtain ⟨hSector, hLower, _⟩ := hk a ha
      have hCount : (n : ℝ) ≤ 6 := by rcases hSector with rfl | rfl <;> norm_num
      have hRoom : (6 : ℝ) ≤ 40 + (j : ℝ)^2 := by
        nlinarith only [sq_nonneg (j : ℝ)]
      exact ⟨by linarith only [hBase, hLower], hCount.trans (hRoom.trans (labelCount j))⟩
  apply Fields.inner_eq_zero_of_wave_disjoint (x := base c)
  intro n
  filter_upwards [hSupport n, hv n] with k hk hExcess a ha
  by_contra hNonzero
  obtain ⟨hEnergy, hCount⟩ := hk a ha
  have hEnergyNonneg : 0 ≤ Body.energy c k := by linarith only [hBase, hEnergy]
  have hFree : (freeTotal c.hbar k).1 = Body.energy c k * c.mass :=
    (div_eq_iff hMass.ne').mp (by
      simpa only [Body.energy, sumEnergy, id_eq] using Fields.freeTotal_div_mass c k)
  have hRadii : 1 + baseMass j ≤ scale * (1 + (freeTotal c.hbar k).1) := by
    rw [hFree, mul_add, mul_one, mul_left_comm scale (Body.energy c k)]
    linarith only [hScale, hEnergy, mul_le_mul_of_nonneg_left hScaleMass hEnergyNonneg]
  have hPower := pow_le_pow_left₀ (show 0 ≤ 1 + baseMass j by linarith only [hBase])
    hRadii (1000 : ℕ)
  rw [mul_pow] at hPower
  exact (hExcess a hNonzero).not_ge (hCount.trans hPower)

end QG.Scalar.Measurements.Laboratory
