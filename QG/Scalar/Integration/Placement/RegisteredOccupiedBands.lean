import QG.Canonical.CellRegion
import QG.Scalar.Fields.Returns.Closing.RareReturnOuterInstalledOrder
import QG.Scalar.Fields.Returns.Sharp.SharpVacancyChains
import QG.Scalar.Integration.Splitting.RegisteredOuterBands
import QG.Scalar.Integration.Placement.RegisteredVacancyGuards

/-! The band laws of an occupied factor on the canonical cell carrier. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel ScalarModel.BH Boson Fields Scattering
open Canonical.RadialDelay (Windows energy legEnergy)
open Scattering.RadialRegistration (base)
open private fitted_energy_eq_body fitted_legEnergy_eq_frequency from QG.Scalar.BlackHoles.Binding.Vacancies.BindingFitted

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096

/-- A single positive carrier start suffices for the occupied factors. -/
theorem exists_occupiedCarrierStart :
    ∃ Ec₀ : ℝ, 0 < Ec₀ ∧ ∀ E ≥ Ec₀, (Real.log E) ^ 3 / E ≤ 1 := by
  have hLim := (Real.isLittleO_pow_log_id_atTop (n := 3)).tendsto_div_nhds_zero
  have hSmall : ∀ᶠ E : ℝ in atTop, (Real.log E) ^ 3 / E < 1 :=
    hLim.eventually (eventually_lt_nhds zero_lt_one)
  obtain ⟨a, ha⟩ := eventually_atTop.mp hSmall
  refine ⟨max 1 a, zero_lt_one.trans_le (le_max_left _ _), fun E hE => ?_⟩
  exact (ha E ((le_max_right _ _).trans hE)).le

/-- The occupied carrier is above the band's low window, starts at count
five and carries positive energy in an interval of leg frequencies at most
one. Together with signed energy transfer these give all the band laws. -/
theorem occupiedCarrier_bands {c : Constants} {W : Windows} {Ec₀ Ec B K : ℝ}
    {P : Op completedHilbert} (hEc₀ : 0 < Ec₀)
    (hLog : ∀ E ≥ Ec₀, (Real.log E) ^ 3 / E ≤ 1) (hEc : Ec₀ ≤ Ec)
    (hGap : B / 2 < c.mass * Ec) (hP : Body.project P)
    (hCarrier : ∀ u n, ∀ᵐ k ∂volume, ∀ σ,
      (base c).F.wave n (P u) k σ ≠ 0 → Canonical.CellRegion.carrier c W Ec k)
    (U : Unitary completedHilbert completedHilbert)
    (hSandwich : ∀ u, U u - u = P (U (P u) - P u))
    (hK : 0 < K)
    (hTransfer : ∀ d > (0 : ℝ), ∀ v, boundedEnergy (base c) d v →
      boundedEnergy (base c) (K * d) (U v) ∧ boundedEnergy (base c) (K * d) (U.symm v)) :
    OuterBands c B K U := by
  have hFloor : ∀ u n, ∀ᵐ k ∂volume, ∀ σ,
      (base c).F.wave n (P u) k σ ≠ 0 → Ec ≤ Body.energy c k := by
    intro u n
    filter_upwards [hCarrier u n] with k hk σ hσ
    have hE : Ec ≤ energy c k := (hk σ hσ).1
    rwa [fitted_energy_eq_body] at hE
  have hFixed (v : completedHilbert.E)
      (hDisjoint : ∀ n, ∀ᵐ k ∂volume, ∀ σ,
        (base c).F.wave n v k σ ≠ 0 → ¬ Canonical.CellRegion.carrier c W Ec k) :
      U v = v ∧ U.symm v = v := by
    have hZero : P v = 0 := by
      apply projection_annihilates_of_inner (x := base c) hP
      apply inner_eq_zero_of_wave_disjoint (x := base c)
      intro n
      filter_upwards [hDisjoint n, hCarrier v n] with k hd hc σ hσ
      by_contra hp
      exact hd σ hσ (hc σ hp)
    have hFix : U v = v := sub_eq_zero.mp (by
      rw [hSandwich v, hZero, map_zero, sub_zero, map_zero])
    exact ⟨hFix, U.symm_apply_eq.mpr hFix.symm⟩
  refine ⟨hK, fun _ hv =>
    rareReturn_outer_occupied_fixes_window (x := base c) hP U hGap hFloor hSandwich hv,
    hTransfer, ?_, ?_⟩
  · intro v hv
    apply hFixed v
    intro n
    by_cases hn : 4 < n
    · filter_upwards [(finiteCount_iff (x := base c) 4 v).mp hv n hn] with k hk σ hσ
      exact (hσ (congrFun hk σ)).elim
    · exact Eventually.of_forall fun k _ _ hk => hn (by
        have hCount : 5 ≤ n := hk.2.1
        omega)
  · intro v hv
    apply hFixed v
    intro n
    filter_upwards [hv n] with k hk σ hσ h
    obtain ⟨hStart, _, _, _, lo, hi, _, _, hHi, _, hShare⟩ := h
    have hEnergy : Ec₀ ≤ energy c k := hEc.trans hStart
    have hHiOne : hi ≤ 1 := hHi.trans (hLog _ hEnergy)
    have hEmpty : Finset.univ.filter (fun i => legEnergy c (k i) ∈ Icc lo hi) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hiMem
      have hLeg : legEnergy c (k i) ≤ hi := (Finset.mem_filter.mp hiMem).2.2
      rw [fitted_legEnergy_eq_frequency] at hLeg
      exact (hk σ hσ i).not_ge (hLeg.trans hHiOne)
    rw [hEmpty, Finset.sum_empty] at hShare
    linarith only [hShare, hEc₀.trans_le hEnergy]

end QG.Scalar.Integration.RegisteredSplitting
