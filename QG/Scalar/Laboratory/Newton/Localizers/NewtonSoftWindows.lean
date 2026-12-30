import QG.Scalar.Integration.Splitting.RegisteredSpeciesInstallation
import QG.Scalar.Laboratory.Newton.Localizers.NewtonSoftGenerator

/-! The final conversion on a simultaneous one-leg and total-energy cut. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.BH Boson Fields Scattering Recognition
open QG.Scalar.Integration.RegisteredConversionGate QG.Scalar.Integration.RegisteredConversionRow QG.Scalar.Integration.RegisteredConversionWindow
open QG.Scalar.Integration.RegisteredSpeciesCompression QG.Scalar.Integration.RegisteredSpeciesConversion QG.Scalar.Integration.RegisteredSpeciesBlocks
open QG.Scalar.Integration.RegisteredSplitting
open Scattering.RadialRegistration (base)
open private mass_pos from QG.Scalar.Fields.Occupation.SpatialEnergy
open private energy_wave from QG.Scalar.Scattering.LowerClock.LowerClockGate
open private boundedEnergy_energyProjection from QG.Scalar.Integration.Splitting.RegisteredConversionRow

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 4096

variable {c : Constants} {R : ℝ} {v : completedHilbert.E}

/-- A physical energy projection preserves the strict one-leg bound. -/
theorem NewtonSoftLegs.project (h : NewtonSoftLegs c R completedSectors v)
    {A : Set ℝ} (hA : MeasurableSet A) :
    NewtonSoftLegs c R completedSectors ((base c).F.energy.P A v) := by
  intro n
  filter_upwards [h n, energy_wave (base c) hA n v] with k hk hp hne
  apply hk
  intro hz
  apply hne
  refine hp.trans ?_
  split
  · exact hz
  · rfl

/-- The position operator need only preserve the absence of a leg
at or above the original conversion frequency floor. -/
def NewtonSoftPosition (c : Constants) (first : ℕ) (L : ℕ → Op completedHilbert) : Prop :=
  ∀ j ≥ first, ∀ u, NewtonSoftLegs c (r j) completedSectors u →
    NewtonSoftLegs c (r j) completedSectors (L j u)

private theorem soft_gate (h : NewtonSoftLegs c R completedSectors v)
    {j : ℕ} (hj : r j ≤ R) (price : ℝ) {g : ℝ → ℂ} (hg : IsBoundedBorel g) :
    NewtonSoftLegs c (r j) completedSectors
      (gate c (r j) price ((base c).F.energy.bounded g v)) := by
  have hPower : R^(-(1/8):ℝ) ≤ (r j)^(-(1/8):ℝ) :=
    Real.rpow_le_rpow_of_nonpos (by unfold r; positivity) hj (by norm_num)
  intro n
  filter_upwards [h n, fock_energy_bounded_wave (base c).F hg n v,
    gate_wave c (r j) price n ((base c).F.energy.bounded g v)] with k hk hm hp hne i
  refine (hk ?_ i).trans_le hPower
  intro hz
  apply hne
  rw [hp]
  split
  · refine hm.trans ?_
    change g (freeTotal c.hbar k).1 • completedSectors.wave n v k = 0
    rw [hz, smul_zero]
  · rfl

variable {D : PairDyads} {s : Schedule} {stage : ℕ → ℕ} {a : ℝ} {ha : 0 < a}
    {L : ℕ → Op completedHilbert} {B : ℝ} {first : ℕ}

private theorem soft_row (hL : NewtonSoftPosition c first L)
    (h : NewtonSoftLegs c R completedSectors v)
    (hE : boundedEnergy (base c) (c.mass * R / 4) v) {j : ℕ} (hj : first ≤ j) :
    speciesRow D c s stage ha L j v = 0 := by
  rcases le_or_gt (r j) R with hR | hR
  · let K := stageFockHamiltonian D c (completedSectors.fock c.hbar) ha (r j)
    let price := (stage j : ℝ)^(-(3/4):ℝ)
    have hx {g : ℝ → ℂ} (hg : IsBoundedBorel g) :
        sandwich c stage j (L j) K ((base c).F.energy.bounded g v) = 0 := by
      let P := gate c (r j) price
      let y := (base c).F.energy.bounded g v
      have hz : K (L j (P y)) = 0 := newton_soft_generator D ha (hL j hj _ (soft_gate h hR price hg))
      change P (L j (K (L j (P y)))) = 0
      rw [hz, map_zero, map_zero]
    unfold speciesRow
    rw [row_apply]
    have hW := hx (wide_borel c j)
    have hN := hx (bbMul (narrow_borel c s j) (narrow_borel c s j))
    let E : Spectrum completedHilbert := (base c).F.energy
    let W := E.bounded (wide c j)
    let N := E.bounded (fun e => narrow c s j e * narrow c s j e)
    let T := sandwich c stage j (L j) K
    change T (W v) = 0 at hW
    change T (N v) = 0 at hN
    change (1 / 2 : ℂ) • (N (T (W v)) + W (T (N v))) = 0
    rw [hW, hN, map_zero, map_zero, zero_add, smul_zero]
  · exact row_zero_of_boundedEnergy s stage j (L j) _
      (div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hR (mass_pos c)) (by norm_num)) hE

/-- The same leg bound works on each slab and both boundary terms.
Beyond the last relevant dyad the right energy window vanishes. -/
theorem newton_soft_windows {V : Unitary completedHilbert completedHilbert}
    (installed : Installed D c s stage ha L B first V) (hB : 0 < B)
    (hL : NewtonSoftPosition c first L)
    (h : NewtonSoftLegs c R completedSectors v)
    (hE : boundedEnergy (base c) (c.mass * R / 4) v) :
    V v = v ∧ V.symm v = v := by
  have hCut {A F : Set ℝ} (hA : MeasurableSet A) (hF : MeasurableSet F) (m : ℕ) :
      compression D c s stage ha L A first m ((base c).F.energy.P F v) = 0 := by
    let y : completedHilbert.E := (base c).F.energy.P F v
    refine (compression_apply D c s stage ha L A first m y).trans ?_
    rw [Finset.sum_eq_zero, map_zero]
    intro j hj
    exact soft_row hL ((h.project hF).project hA)
      (boundedEnergy_energyProjection (c := c) hA
        (boundedEnergy_energyProjection (c := c) hF hE)) (Finset.mem_Ico.mp hj).1
  obtain ⟨G,U,C,hU,rfl,hGraph,hOff,hOn⟩ := installed
  have hI := (rareReturn_outerDyadicSlab_laws hB).1
  have hJ := (rareReturn_outerDyadicBoundaryWindow_laws hB).1
  refine outerDyadic_fixed_of_bounded hB (Kslab D c s stage ha L B first)
    (Kfull D c s stage ha L B first) (Kdiag D c s stage ha L B first)
    hU (-1/c.hbar) hGraph hOff hOn v ?_ ?_ ?_
  · exact fun j => hCut (hI j) (hI j) (last c B first j)
  · exact fun j => hCut (hJ j) (hJ j) (last c B first j)
  · intro j
    have H i := hCut ((hJ j).inter (hI i)) (hJ j) (last c B first j)
    exact (add_apply ..).trans ((congrArg₂ (· + ·) (H j) (H (j + 1))).trans (zero_add _))

end QG.Scalar.Laboratory
