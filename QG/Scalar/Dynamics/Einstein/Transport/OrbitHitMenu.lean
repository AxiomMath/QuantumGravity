import QG.Scalar.Dynamics.Radiation.ThinShells.BroadHitMenu
import QG.Scalar.Dynamics.Einstein.Transport.OrbitSelectedMass

/-! A fixed detector menu for the selected band on unit-strength entries. -/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel ScalarModel.BH Boson Fields Radiation
open Scattering.RadialRegistration (base)
open Canonical.RadialDelay (Windows)
open private amplitude_congr from QG.Scalar.Fields.Returns.Laws.ScalarParity

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000

/-- The menu is fixed before the scale, label, fluctuation
and requested power. At a fixed window the compactness test is only
on the undilated label. -/
theorem orbit_hit_menu (c : Constants) (C : ℕ → Set RealFrameAmbient)
    (hC : ∀ j, TotallyBounded (C j)) :
    ∃ G, BroadHitMenu c G ∧
      ∀ {W : Windows} {L : ℕ → ℝ} {x : ℕ → Amp},
      Tendsto L atTop atTop → BroadEntry c L (fun _ => 1) x →
      BroadFrequencyLarge W L x →
      ∀ {R D : ℕ → ℝ} {v : ℕ → completedHilbert.E}, BroadInputs (base c) L R D v →
      ∀ p > (0 : ℝ), ∀ᶠ n in atTop,
        let u : completedHilbert.E :=
          pulseLabFrame (base c) completedSectors (L n) (broadFrameLabel c L x n) (v n)
        ∀ j, L n^(99/100:ℝ)/8 ≤ c.mass*r j → c.mass*r j ≤ 8*L n → ampLp (x n) ∈ C j →
          ∃ P ∈ G j, ‖u-P u‖ ≤ L n^(-p)*D n := by
  let κ (j : ℕ) := (8 * (c.mass * r j))^(100/99:ℝ)
  obtain ⟨G,hG,hTest⟩ := broad_selected_detectors c _
    (fun j => broad_compact_dilate (hC j) (b := κ j) zero_lt_one)
  refine ⟨G,hG,?_⟩
  intro W L x hL hx hLarge R D v h p hp
  filter_upwards [hL.eventually_ge_atTop 1,orbit_selected_mass hLarge hL hx,hTest hL h p hp]
    with n hl hMass hTest
  intro u j hLo hHi hMem
  have hl₀ := zero_lt_one.trans_le hl
  have hScale : L n ≤ κ j := by
    have hSmall : L n^(99/100:ℝ) ≤ 8 * (c.mass * r j) := by linarith only [hLo]
    have h' := Real.rpow_le_rpow (Real.rpow_nonneg hl₀.le _) hSmall
      (by norm_num : (0:ℝ) ≤ 100/99)
    rw [← Real.rpow_mul hl₀.le,show (99/100:ℝ)*(100/99)=1 by norm_num,Real.rpow_one] at h'
    exact h'
  have hf := hx.input.valid n
  obtain ⟨P,hP,hNear⟩ := hTest j hLo hHi (x n) hf
    ⟨L n,⟨hl,hScale⟩,x n,hf,hMem,rfl⟩ (hMass j hLo hHi)
  have hLabel := toAmp_toEnergy c (x n)
  have hFrame : u = completedSectors.scaling (L n)
      (completedSectors.displacement (L n • x n) (v n)) := by
    have hAmp := (amplitude_congr hLabel).mpr hf
    have hW := completedSectors.displacement_congr (line_valid hAmp (L n))
      (line_valid hf (L n)) (hLabel.const_smul (L n))
    change completedSectors.scaling (L n)
      (completedSectors.displacement (L n • toAmp c (toEnergy c (x n))) (v n)) = _
    rw [hW]
  exact ⟨P,hP,by rw [hFrame]; exact hNear⟩

end QG.Scalar.Dynamics.Einstein
