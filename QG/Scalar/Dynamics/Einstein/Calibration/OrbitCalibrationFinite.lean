import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationBank
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationSupport

/-! On the simultaneous physical cut the full Stone generator is
the finite middle bank. The cut also records the exact exclusion used
to remove the sharp gates in the middle bank. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields
open MeasureTheory Recognition Scattering Scattering.ParticleCalibration QG.Spectral
open Scattering.RadialRegistration (base)
open Canonical.RadialDelay (Windows)
open scoped Classical
set_option maxRecDepth 4096
open Canonical.RadialDelay (windowSet)
open Canonical.CellRegion (carrier)

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096

variable {c : Constants} {W : Windows} {start D : ℝ} {first : ℕ} {F : Table c}
    {L : ℕ → ℝ} {x : ℕ → Amp} {v : ℕ → completedHilbert.E}
variable {η l : ℝ} {z : completedHilbert.E}

def OrbitCalibrationCut (c : Constants) (W : Windows) (start D η l : ℝ)
    (z : completedHilbert.E) : Prop :=
  ∀ m, ∀ᵐ k ∂volume, completedSectors.wave m z k ≠ 0 →
    η*l ≤ (freeTotal c.hbar k).1 ∧ (freeTotal c.hbar k).1 ≤ 2*l ∧
    (∑ i, (c.hbar * ‖k i‖)^2) ≤ D^2 ∧ ¬(k ∈ windowSet c W m ∨ carrier c W start k)

theorem OrbitCalibrationCut.energy (h : OrbitCalibrationCut c W start D η l z) :
    boundedEnergy (base c) (2*l) z := by
  apply (boundedEnergy_iff (x := base c) _ _).mpr
  intro m
  filter_upwards [h m] with k hk hEnergy
  by_contra hn
  exact (not_le.mpr hEnergy) (hk hn).2.1

private theorem orbit_calibration_dyad_zero (F : Table c) {d : ℕ}
    (h : gate (base c) W start D d z = 0) :
    dyad (base c) W start D first F d z = 0 := by
  unfold dyad
  split
  · generalize F (W.stage (2^d)) = ps
    induction ps with
    | nil => rfl
    | cons P ps ih =>
      erw [atScale, List.map_cons, List.sum_cons, add_apply]
      rw [atScale] at ih
      rw [ih,add_zero,BandKernel.entry]
      change ((2:ℝ)^d)^2 • gate (base c) W start D d
        (P.lab (base c) d (gate (base c) W start D d z)) = 0
      erw [h, map_zero, map_zero, smul_zero]
  · rfl

theorem orbit_calibration_finite (cal : Calibration c W start D first F) (i : ℕ) (hη : 0 < η) :
    ∀ᶠ l : ℝ in atTop, ∀ {z}, OrbitCalibrationCut c W start D η l z →
      Graph (cal.colour i).spectrum.operator z (orbitCalibrationSum c W start D first F i l z) := by
  filter_upwards [orbit_calibration_support c W start D hη, eventually_ge_atTop (0:ℝ)] with l hS hl
  intro z hz
  obtain ⟨m₀,_,_,hpast⟩ := past_of_boundedEnergy (base c) i (2*l) (by positivity)
  let m := max m₀ (⌊l^2⌋₊+1)
  apply ((cal.colour i).graph m z _ (hpast m (le_max_left _ _) z hz.energy)).2
  have hsub : orbitCalibrationBank W first i l ⊆ dyads i m := by
    intro d hd
    have hd' := Finset.mem_Iic.mp (Finset.mem_filter.mp hd).1
    exact mem_dyads.mpr ⟨(Nat.lt_succ_of_le ((Nat.sqrt_le_self d).trans hd')).trans_le
      (le_max_right _ _), ((orbitCalibrationBank.mem cal).mp hd).2.1⟩
  symm
  erw [generator_apply, orbitCalibrationSum, sum_apply]
  apply Finset.sum_subset hsub
  intro d hd hn
  by_cases hfirst : first ≤ d
  · apply orbit_calibration_dyad_zero
    apply completedSectors.ext
    intro n
    have hzero : completedSectors.wave n (0 : completedHilbert.E) =ᵐ[volume] 0 := by
      simpa only [zero_smul] using completedSectors.wave_smul n 0 0
    filter_upwards [gate_wave (base c) W start D d n z, hz n, hzero] with k hg hk h₀
    change completedSectors.wave n (gate (base c) W start D d z) k =
      (gateValue c W start D d k : ℂ) • completedSectors.wave n z k at hg
    erw [hg,h₀,Pi.zero_apply]
    by_cases h : completedSectors.wave n z k = 0
    · rw [h,smul_zero]
    have hgate : gateValue c W start D d k = 0 := by
      by_contra hne
      obtain ⟨hlo,hhi,hsq,_⟩ := hk h
      exact hn ((orbitCalibrationBank.mem cal).mpr
        ⟨hfirst,(mem_dyads.mp hd).2,hS d (cal.late d hfirst) hlo hhi hsq hne⟩)
    rw [hgate,Complex.ofReal_zero,zero_smul]
  · rw [dyad,ite_eq_right hfirst]
    rfl

end QG.Scalar.Dynamics.Einstein
