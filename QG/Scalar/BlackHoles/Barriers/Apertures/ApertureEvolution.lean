import QG.Scalar.BlackHoles.Barriers.Apertures.ApertureFamily
import QG.Scalar.BlackHoles.Barriers.Apertures.ApertureTravelError

/-! Existence and the mass law for the measured travelling aperture.
The change of variables to the stationary spectrum leaves only the
continuous mask inside the integral as the density varies. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel.BH
open QG.Canonical.Aperture (Family Travel massRange)
open scoped Topology

namespace QG.Scalar.Barriers

theorem aperture_weighted_continuous (d : Taper) {i : Multiplet} (hi : i ∈ d.list) :
    ContinuousOn (fun ρ => ∫ z in Ioi 0, apertureWeightedChannel d i ρ z) (Ioi 0) := by
  have h : IntegrableOn (apertureChannel d i) (Ioi 0) := taper_integrable d hi
  refine continuousOn_of_dominated (F := apertureWeightedChannel d i)
    (fun ρ _ => (apertureWeightedChannel_integrable d hi ρ).aestronglyMeasurable) ?_ h ?_
  · intro ρ _
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
    have hb := apertureWeightedChannel_bounds d hi ρ hz
    rw [Real.norm_of_nonneg hb.1]
    exact hb.2
  · apply Eventually.of_forall
    intro z
    have hd : ContinuousOn (fun ρ : ℝ => z / ρ) (Ioi 0) :=
      continuousOn_const.div continuousOn_id fun _ hρ => (mem_Ioi.mp hρ).ne'
    exact ((((d.opening.1 0).1.continuous.comp_continuousOn hd).mul continuousOn_const).pow 2).mul
      continuousOn_const

theorem accepted_continuous (d : Taper) : ContinuousOn (accepted d) (Ioi 0) := by
  have h : ContinuousOn (fun ρ => ∑ i ∈ d.list, (multiplicity i : ℝ) *
      ∫ z in Ioi 0, apertureWeightedChannel d i ρ z) (Ioi 0) :=
    continuousOn_finsetSum _ fun _ hi => continuousOn_const.mul (aperture_weighted_continuous d hi)
  apply (h.div (continuousOn_id.pow 2) (fun _ hρ => pow_ne_zero _ (mem_Ioi.mp hρ).ne')).congr
  intro ρ hρ
  simp only [Pi.div_apply, Pi.pow_apply, id_eq]
  rw [← accepted_rescale d hρ]
  exact (mul_div_cancel_left₀ _ (pow_ne_zero 2 (mem_Ioi.mp hρ).ne')).symm

variable {F : Barrier} (E : Family F)

theorem aperture_rate_ready :
    ∀ᶠ j : ℕ in atTop, ∀ c ∈ massRange j,
      statRate (E.design c) ∈ Ioo (0:ℝ) 0.0001 ∧
      discrepancy (E.design c) (0.0001 * statRate (E.design c)) := by
  obtain ⟨u, hu, he⟩ := E.rate
  obtain ⟨C, hC⟩ := eventually_atTop.1 he
  have hr : Tendsto r atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  filter_upwards [(hr.const_mul_atTop (by norm_num : (0:ℝ) < 0.45)).eventually_ge_atTop C]
    with j hj
  intro c hc
  obtain ⟨⟨hl, hh⟩, hd⟩ := hC c (hj.trans hc.1)
  exact ⟨⟨hu.trans hl, hh⟩, hd⟩

/-- A single density function for every measured mass, through the full
radiating interval. The floor is chosen before the clock schedule. -/
theorem bounded_travel_exists :
    ∃ n : ℕ, ∀ s : Schedule, n ≤ s.floor → ∃ b : Travel E s,
      ∀ j ≥ s.floor, ∀ c ∈ massRange j, ∀ y ∈ Icc (0:ℝ) 200,
        b.density c y ∈ Ioo (0.97:ℝ) 1.01 := by
  obtain ⟨n, hn⟩ := eventually_atTop.1 (aperture_rate_ready E)
  exact ⟨n, fun s hs => apertureTravel_exists E accepted_continuous s
    (fun j hj => hn j (hs.trans hj))⟩

end QG.Scalar.Barriers
