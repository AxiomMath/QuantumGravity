import QG.Canonical.RadialDelay
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicCoverPrice
import QG.Scalar.Fields.Occupation.SpatialEnergy
import QG.Scalar.Integration.Operations.DyadicClockMesh

/-! Support of the actual slow cube modes in the enlarged energy annulus. -/

noncomputable section

open Set

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel ScalarModel.BH Fields
open Canonical.RadialDelay (legEnergy)
open private radialDyad_pos from QG.Scalar.Integration.Operations.DyadicClockMesh
open private mass_pos from QG.Scalar.Fields.Occupation.SpatialEnergy
open private wickVertexRing_norm from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexPlateauBand
open private wickVertexCubeFamily_cell_subset
  from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexCubeOccupation

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

def slowCubeScale (k : ℕ) : ℝ := r k / 4

def slowCubeWidth (k : ℕ) : ℝ := 4 * Real.sqrt (Real.log (2 + r k))

def slowCubeLo (c : Constants) : ℝ := c.hbar / (48 * c.mass)

def slowCubeHi (c : Constants) : ℝ := 24 * c.hbar / c.mass

private theorem slow_cube_scale_pos (k : ℕ) : 0 < slowCubeScale k :=
  div_pos (radialDyad_pos k) (by norm_num)

private theorem slow_cube_width_pos (k : ℕ) : 0 < slowCubeWidth k := by
  have hr := radialDyad_pos k
  exact mul_pos (by norm_num) (Real.sqrt_pos_of_pos (Real.log_pos (by linarith)))

private theorem slow_cube_log_sqrt {k : ℕ} (hk : 2 ≤ r k) :
    Real.sqrt (Real.log (2 + r k)) ≤ 2 * Real.sqrt (Real.log (r k)) := by
  have hlog : 0 ≤ Real.log (r k) := Real.log_nonneg (by linarith)
  have hp : 2 + r k ≤ (r k) ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hk) (show 0 ≤ r k + 1 by linarith)]
  have hcomp := Real.log_le_log (by positivity : 0 < 2 + r k) hp
  rw [Real.log_pow, Nat.cast_ofNat] at hcomp
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  rw [mul_pow, Real.sq_sqrt hlog]
  linarith

private theorem slow_cube_ring_bounds {N k : ℕ} (hN : 0 < N) (hk : 2 ≤ r k)
    (v : WickVertexShellCell N)
    (hv : ∃ x ∈ v.region, x ∈ wickVertexPhysicalShell (slowCubeScale k) (slowCubeWidth k)) :
    1 / (48 * r k * Real.sqrt (Real.log (r k))) ≤ (2 : ℝ) ^ v.1 ∧
      (2 : ℝ) ^ v.1 ≤ 4 / r k := by
  have hr := radialDyad_pos k
  have hs := slow_cube_scale_pos k
  have hw := slow_cube_width_pos k
  have hlog : 0 < Real.log (r k) := Real.log_pos (by linarith)
  obtain ⟨hLo, hHi⟩ := wickVertexDyadic_cell_widths hN hs hw v hv
  constructor
  · apply (div_le_iff₀ (by positivity : 0 < 48 * r k * Real.sqrt (Real.log (r k)))).mpr
    calc
      1 ≤ (slowCubeScale k * (2 : ℝ) ^ v.1) * (24 * slowCubeWidth k) :=
        (div_le_iff₀ (by positivity)).mp hLo
      _ = (2 : ℝ) ^ v.1 * ((24 * r k) * Real.sqrt (Real.log (2 + r k))) := by
        unfold slowCubeScale slowCubeWidth
        ring
      _ ≤ (2 : ℝ) ^ v.1 * ((24 * r k) * (2 * Real.sqrt (Real.log (r k)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (slow_cube_log_sqrt hk) (by positivity))
          (by positivity)
      _ = _ := by ring
  · apply (le_div_iff₀ hr).mpr
    unfold slowCubeScale at hHi
    nlinarith only [hHi]

/-- A mode from a cell meeting the slow shell vanishes off the enlarged annulus. -/
theorem slow_cube_mode_zero_off {N k : ℕ} (C : WickVertexCubeFamily N) (c : Constants)
    (hk : 2 ≤ r k) (l : WickVertexCubeLabel N)
    (hl : ∃ p ∈ WickVertexShellCell.region (⟨l.ring, l.cell⟩ : WickVertexShellCell N),
      p ∈ wickVertexPhysicalShell (slowCubeScale k) (slowCubeWidth k))
    {x : Space3} (hx : x ∉ legEnergy c ⁻¹'
      Icc (slowCubeLo c / (r k * Real.sqrt (Real.log (r k)))) (slowCubeHi c / r k)) :
    C.mode l x = 0 := by
  apply wickVertexCubeMode_zero_off C l
  intro hCube
  obtain ⟨hLo, hHi⟩ := slow_cube_ring_bounds C.positive hk ⟨l.ring, l.cell⟩ hl
  obtain ⟨hNormLo, hNormHi⟩ := wickVertexRing_norm (by positivity)
    (wickVertexCubeFamily_cell_subset C.positive l.ring l.cell hCube)
  have hr := radialDyad_pos k
  have hm := mass_pos c
  have hlog : 0 < Real.log (r k) := Real.log_pos (by linarith)
  have hL := Real.sqrt_pos_of_pos hlog
  have hq : 0 ≤ c.hbar / c.mass := div_nonneg c.quantum.le hm.le
  apply hx
  change legEnergy c x ∈ Icc _ _
  constructor
  · calc
      _ = (c.hbar / c.mass) * (1 / (48 * r k * Real.sqrt (Real.log (r k)))) := by
        unfold slowCubeLo
        field_simp [hm.ne', hr.ne', hL.ne']
      _ ≤ (c.hbar / c.mass) * ‖x‖ := mul_le_mul_of_nonneg_left (hLo.trans hNormLo) hq
      _ = legEnergy c x := by unfold legEnergy; ring
  · calc
      legEnergy c x = (c.hbar / c.mass) * ‖x‖ := by unfold legEnergy; ring
      _ ≤ (c.hbar / c.mass) * (6 * (4 / r k)) :=
        mul_le_mul_of_nonneg_left (hNormHi.trans (mul_le_mul_of_nonneg_left hHi (by norm_num))) hq
      _ = _ := by unfold slowCubeHi; ring

end QG.Scalar.Integration.RegisteredSplitting
