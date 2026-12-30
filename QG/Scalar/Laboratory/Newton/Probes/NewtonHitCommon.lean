import QG.Scalar.Laboratory.Newton.Localizers.NewtonColourFinite
import QG.Scalar.Laboratory.Newton.Localizers.NewtonColourInterval
import QG.Scalar.Integration.LocalTests.RegisteredVisibleCuts

/-! A common finite visible list throughout the energy band of a dyad. -/

noncomputable section

open ContinuousLinearMap Filter MeasureTheory Set

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.BH Boson Fields Recognition Scattering QG.Spectral
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open private newton_colour_visible_eq from QG.Scalar.Laboratory.Newton.Localizers.NewtonColourFinite
open private outer_projection_of_subset from QG.Scalar.Fields.Returns.Closing.RareReturnOuterDiagonalGraph
open private reached_prefix_mass_pos from QG.Scalar.Fields.Returns.Gap.RareReturnReachedPrefixSupport

set_option autoImplicit false
set_option synthInstance.maxSize 4096

private theorem small_dyad_energy {i j : ℕ} (hj : 84 ≤ j)
    (hi : (r i)^4 < (r j)^3) : 16 * (10^5 * r i) < r j := by
  have hRi : 0 < r i := by unfold r; positivity
  have hRj : 0 < r j := by unfold r; positivity
  have hScale : ((2 : ℝ)^21)^4 ≤ r j := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) hj
  have hPower : ((2 : ℝ)^21 * r i)^4 < (r j)^4 := calc
    _ = ((2 : ℝ)^21)^4 * (r i)^4 := mul_pow _ _ _
    _ < ((2 : ℝ)^21)^4 * (r j)^3 := mul_lt_mul_of_pos_left hi (by positivity)
    _ ≤ r j * (r j)^3 := mul_le_mul_of_nonneg_right hScale (pow_nonneg hRj.le _)
    _ = _ := by ring
  have hRatio : (2 : ℝ)^21 * r i < r j :=
    (pow_lt_pow_iff_left₀ (mul_nonneg (by positivity) hRi.le) hRj.le (by decide)).mp hPower
  calc
    16 * (10^5 * r i) = (16 * 10^5) * r i := by ring
    _ ≤ (2 : ℝ)^21 * r i := mul_le_mul_of_nonneg_right (by norm_num) hRi.le
    _ < r j := hRatio

private theorem common_carrier_zero (c : Constants) (visible i : ℕ) (stage : ℕ → ℕ)
    {d : ℝ} (hSmall : c.mass * (10^5 * r i) < d - 3 * (d/1000))
    {v : completedHilbert.E} (hv : (base c).F.energy.P (newtonColourBand d 3) v = v) :
    outerVisibleCarrierProjection completedSectors c visible i stage v = 0 := by
  let E := (base c).F.energy
  let D := outerVisibleCarrierProjection completedSectors c visible i stage
  let cap := c.mass * (10^5 * r i)
  have hBand : MeasurableSet (newtonColourBand d 3) := measurableSet_Icc
  have hCom := DFunLike.congr_fun (visible_energy_cut c visible i stage hBand).eq v
  change D (E.P (newtonColourBand d 3) v) = E.P (newtonColourBand d 3) (D v) at hCom
  rw [hv] at hCom
  have hDisjoint : newtonColourBand d 3 ∩ Iic cap = newtonColourBand d 3 ∩ ∅ := by
    rw [inter_empty]
    refine Set.eq_empty_iff_forall_notMem.mpr fun x hx => ?_
    exact (hSmall.trans_le hx.1.1).not_ge hx.2
  have hCap : E.P (Iic cap) (D v) = D v := visible_energy_cap c visible i stage v
  exact hCap.symm.trans ((newton_colour_agree E hBand measurableSet_Iic MeasurableSet.empty
    hDisjoint hCom.symm).trans ((lawZero E MeasurableSet.empty (D v)).mp measure_empty))

/-- One finite visible list works for all energies comparable to the
reference dyad and contains only indices meeting the soft-scale bound. -/
theorem newton_hit_common (c : Constants) (visible : ℕ) (stage : ℕ → ℕ) :
    ∀ᶠ j : ℕ in atTop, ∃ I : Finset ℕ,
      (∀ i ∈ I, visible ≤ i ∧ (r j)^3 ≤ (r i)^4) ∧
      ∀ (K : ℕ → ℕ → Op completedHilbert) (n : ℕ) (d : ℝ),
        (d/8 ≤ c.mass * r j ∧ c.mass * r j ≤ 8*d) →
        ∀ v : completedHilbert.E, (base c).F.energy.P (newtonColourBand d 3) v = v →
          newtonColourVisible c visible stage K d n v = visibleSum c visible stage K I n v := by
  filter_upwards [eventually_ge_atTop (84 : ℕ)] with j hj
  let upper := 8 * c.mass * r j
  let J := commonIndices c visible (128 * upper)
  refine ⟨J.filter (fun i => (r j)^3 ≤ (r i)^4), ?_, ?_⟩
  · intro i hi
    obtain ⟨hi, hScale⟩ := Finset.mem_filter.mp hi
    exact ⟨(Finset.mem_Ico.mp hi).1, hScale⟩
  intro K n d hComparable v hv
  have hMass : 0 < c.mass := reached_prefix_mass_pos
  have hRadius : 0 < r j := by unfold r; positivity
  have hd : 0 < d := by linarith only [hComparable.2, mul_pos hMass hRadius]
  have hUpper : d ≤ upper := by dsimp only [upper]; linarith only [hComparable.1]
  let E := (base c).F.energy
  have hBand : MeasurableSet (newtonColourBand d 3) := measurableSet_Icc
  have hCeiling : newtonColourBand d 3 ⊆ Iic (128*d) := by
    intro x hx
    exact hx.2.trans (by linarith only [hd])
  have hBound : boundedEnergy (base c) (128*d) v := by
    have hProj := outer_projection_of_subset E hBand measurableSet_Iic hCeiling v
    rwa [show E.P (newtonColourBand d 3) v = v from hv] at hProj
  have hBound' : boundedEnergy (base c) (128*upper) v :=
    boundedEnergy_mono (mul_le_mul_of_nonneg_left hUpper (by norm_num)) hBound
  rw [← newton_colour_visible_eq visible stage K n hBound,
    newton_colour_visible_eq visible stage K n hBound']
  change visibleSum c visible stage K J n v =
    visibleSum c visible stage K (J.filter (fun i => (r j)^3 ≤ (r i)^4)) n v
  simp only [visibleSum, sum_apply, mul_apply_eq_comp]
  symm
  refine Finset.sum_subset (Finset.filter_subset _ _) fun i hi hOff => ?_
  have hSmall : (r i)^4 < (r j)^3 := lt_of_not_ge fun h => hOff (Finset.mem_filter.mpr ⟨hi, h⟩)
  have hCap : c.mass * (10^5 * r i) < d - 3*(d/1000) := by
    have hGap := mul_lt_mul_of_pos_left (small_dyad_energy hj hSmall) hMass
    linarith only [hGap, hComparable.2, hd]
  rw [common_carrier_zero c visible i stage hCap hv, map_zero, map_zero]

end QG.Scalar.Laboratory
