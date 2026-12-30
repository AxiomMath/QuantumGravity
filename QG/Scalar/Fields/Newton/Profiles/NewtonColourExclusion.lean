import QG.Scalar.Scattering.UpperClock.Operators.UpperActiveProjection
import QG.Scalar.Scattering.LowerClock.LowerClockGate
import QG.Scalar.Scattering.RadialRegistration
import QG.Scalar.Fields.Returns.Closing.RareReturnOuterSubtractionGuard

/-! The radial colour exclusion and the occupation support of its complement. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson Scattering
open Scattering.RadialRegistration (base)
open private carrier_perm from QG.Scalar.Scattering.UpperClock.Operators.UpperActiveProjection
open private energy_wave from QG.Scalar.Scattering.LowerClock.LowerClockGate
open private outerSmallSquare_measurable from QG.Scalar.Fields.Returns.Closing.RareReturnOuterSubtractionGuard

set_option autoImplicit false

/-- The colour mask deletes the full carrier when the small-leg square
meets the stage threshold. -/
def newtonColourExclusion (c : Constants) (W : Canonical.RadialDelay.Windows) (Ec B : ℝ) :
    ShellObservable ℝ where
  value n k := if Canonical.CellRegion.carrier c W Ec k ∧
    (W.stage B : ℝ) ^ (-2/3 : ℝ) ≤ outerSmallSquare c B k then 0 else 1
  measurable n := measurable_const.ite
    ((Canonical.CellRegion.carrier_measurable c W Ec n).inter
      (measurableSet_le measurable_const (outerSmallSquare_measurable c B n)))
    measurable_const
  perm n σ k := by
    have hSquare : outerSmallSquare c B (k ∘ σ) = outerSmallSquare c B k :=
      Equiv.sum_comp σ fun i =>
        if frequency c (k i) ≤ (Real.sqrt B)⁻¹ then frequency c (k i)^2 else 0
    simp only [carrier_perm, hSquare]

theorem newtonColourExclusion_bound (c : Constants) (W : Canonical.RadialDelay.Windows)
    (Ec B : ℝ) : ∀ n k, |(newtonColourExclusion c W Ec B).value n k| ≤ 1 := by
  intro n k
  simp only [newtonColourExclusion]
  split_ifs <;> norm_num

theorem newtonColourExclusion_isometry (c : Constants) (W : Canonical.RadialDelay.Windows)
    (Ec B : ℝ) : ∀ (R : Space3 ≃ₗᵢ[ℝ] Space3) n k,
      (newtonColourExclusion c W Ec B).value n (R ∘ k) =
        (newtonColourExclusion c W Ec B).value n k := by
  intro R n k
  have hNorm (i : Fin n) : ‖(R ∘ k) i‖ = ‖k i‖ := R.norm_map (k i)
  have hFrequency (i : Fin n) : frequency c ((R ∘ k) i) = frequency c (k i) :=
    congrArg (fun r : ℝ => c.length * r) (hNorm i)
  have hLeg (i : Fin n) : Canonical.RadialDelay.legEnergy c ((R ∘ k) i) =
      Canonical.RadialDelay.legEnergy c (k i) := by
    simp only [Canonical.RadialDelay.legEnergy, hNorm]
  have hEnergy : Canonical.RadialDelay.energy c (R ∘ k) =
      Canonical.RadialDelay.energy c k := by
    simp only [Canonical.RadialDelay.energy, freeTotal_time, hNorm]
  have hSquare : outerSmallSquare c B (R ∘ k) = outerSmallSquare c B k := by
    unfold outerSmallSquare
    refine Finset.sum_congr rfl fun i _ => ?_
    exact if_congr (by rw [hFrequency i]) (by rw [hFrequency i]) rfl
  simp only [newtonColourExclusion, Canonical.CellRegion.carrier, hEnergy, hLeg, hSquare]

/-- Below the free-energy cap, removing the exclusion multiplier leaves a
vector supported on occupations at most the cube of the dimensionless cap. -/
theorem newtonColourExclusion_count (c : Constants) (W : Canonical.RadialDelay.Windows)
    (Ec B : ℝ) (P : Op completedHilbert)
    (hP : ∀ n (v : completedHilbert.E), ∀ᵐ k ∂volume,
      completedSectors.wave n (P v) k =
        ((newtonColourExclusion c W Ec B).value n k : ℂ) • completedSectors.wave n v k)
    (v : completedHilbert.E) :
    finiteCount (base c) ⌊(16 * B)^3⌋₊
      ((1 - P : Op completedHilbert) ((base c).F.energy.P (Iic (c.mass * (16 * B))) v)) := by
  let u : completedHilbert.E := (base c).F.energy.P (Iic (c.mass * (16 * B))) v
  apply (finiteCount_iff _ _).mpr
  intro n hn
  change completedSectors.wave n (u - P u) =ᵐ[volume] 0
  have hNeg : completedSectors.wave n (-P u) =ᵐ[volume] -completedSectors.wave n (P u) := by
    simpa only [neg_one_smul] using completedSectors.wave_smul n (-1 : ℂ) (P u)
  have hSub : completedSectors.wave n (u - P u) =ᵐ[volume]
      completedSectors.wave n u - completedSectors.wave n (P u) := by
    simpa only [sub_eq_add_neg] using
      (completedSectors.wave_add n u (-P u)).trans (EventuallyEq.rfl.add hNeg)
  have hE := energy_wave (x := base c) (measurableSet_Iic (a := c.mass * (16 * B))) n v
  have hMass : 0 < c.mass := Real.sqrt_pos_of_pos (div_pos c.quantum c.gravity)
  filter_upwards [hSub, hE, hP n u] with k hSub hE hMask
  change completedSectors.wave n (u - P u) k = (0 : Spins n → ℂ)
  change completedSectors.wave n u k =
    (if (freeTotal c.hbar k).1 ∈ Iic (c.mass * (16 * B))
      then completedSectors.wave n v k else 0) at hE
  rw [hSub, Pi.sub_apply, hMask]
  by_cases hCap : (freeTotal c.hbar k).1 ∈ Iic (c.mass * (16 * B))
  · have hEnergy : Canonical.RadialDelay.energy c k ≤ 16 * B :=
      (div_le_iff₀ hMass).mpr
        (by simpa only [mem_Iic, mul_comm (16 * B) c.mass] using hCap)
    have hCarrier : ¬ Canonical.CellRegion.carrier c W Ec k := by
      intro hk
      exact hn.not_ge (Nat.le_floor (hk.2.2.1.trans
        (pow_le_pow_left₀ (Canonical.CellRegion.energy_nonneg c k) hEnergy 3)))
    simp [newtonColourExclusion, hCarrier]
  · rw [ite_eq_right hCap] at hE
    simp [hE]

end QG.Scalar.Fields
