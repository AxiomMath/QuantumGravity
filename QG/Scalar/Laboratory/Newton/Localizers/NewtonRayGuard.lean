import QG.Scalar.Laboratory.Newton.Localizers.NewtonRayEligible
import QG.Scalar.Laboratory.Newton.Localizers.NewtonColourInterval
import QG.Scalar.Integration.Splitting.RegisteredSubtractionMiddle

/-! Exact guard action on the large soft Newton entrance band. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.BH Boson Fields Recognition Scattering
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSubtraction (middle middle_wave)
open private radialDyad_pos from QG.Scalar.Integration.Operations.DyadicClockMesh
open private radialDyad_strictMono from QG.Scalar.Integration.Operations.DyadicStageSelection
open private energy_wave from QG.Scalar.Scattering.LowerClock.LowerClockGate
open private reached_prefix_energy_eq reached_prefix_mass_pos
  from QG.Scalar.Fields.Returns.Gap.RareReturnReachedPrefixSupport
open private outerSubtractionObservable outerSubtraction_mem
  from QG.Scalar.Fields.Returns.Closing.RareReturnOuterSubtractionGuard

set_option autoImplicit false

/-- The outer guard and the energy-windowed middle both fix the soft
entrance vector at every dyad comparable to its energy centre. -/
theorem newton_ray_guard (c : Constants) (visible : ℕ) {stage : ℕ → ℕ}
    (growth : Tendsto stage atTop atTop) {K : ℝ} (hK : 0 < K) :
    ∀ᶠ d : ℝ in atTop, ∀ j : ℕ, d/8 ≤ c.mass * r j ∧ c.mass * r j ≤ 8*d →
      ∀ {N : ℕ} {v : completedHilbert.E}, (N : ℝ) ≤ K*d^2 → finiteCount (base c) N v →
        (base c).F.energy.P (newtonColourBand d 10) v = v →
        (∀ n, ∀ᵐ u ∂volume, completedSectors.wave n v u ≠ 0 →
          ∀ i, frequency c (u i) ≤ (Real.sqrt (8*d/c.mass))⁻¹) →
        outerSubtractionProjection completedSectors c visible (r j) ((stage j : ℝ)^(-3/4 : ℝ)) v = v ∧
        middle c visible stage j v = v := by
  have hm : 0 < c.mass := reached_prefix_mass_pos
  let cap := K * (8*c.mass)^2
  have hCap : 0 < cap := by dsimp only [cap]; positivity
  obtain ⟨B₀, hEligible⟩ := eventually_atTop.mp (newton_ray_eligible c visible hCap)
  have hStage : Tendsto (fun j : ℕ => (stage j : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp growth
  have hPrice : ∀ᶠ j : ℕ in atTop, (stage j : ℝ)^(-3/4 : ℝ) < 1 / (256 * cap) := by
    simpa only [Function.comp_apply, neg_div] using
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3/4)).comp hStage).eventually_lt_const
        (show 0 < 1 / (256 * cap) by positivity)
  obtain ⟨j₀, hLate⟩ := eventually_atTop.mp hPrice
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (8 * (c.mass * B₀)),
    eventually_ge_atTop (8 * (c.mass * r j₀))] with d hd hLarge hStageLarge
  intro j hj N v hN hv hFix hSoft
  have hScale : d ≤ (8*c.mass) * r j := by linarith only [hj.1]
  have hDyad : B₀ ≤ r j :=
    (mul_le_mul_iff_right₀ hm).mp (by linarith only [hLarge, hj.1])
  have hIndex : j₀ ≤ j :=
    radialDyad_strictMono.le_iff_le.mp
      ((mul_le_mul_iff_right₀ hm).mp (by linarith only [hStageLarge, hj.1]))
  have hFrequency : (Real.sqrt (8*d/c.mass))⁻¹ ≤ (Real.sqrt (r j))⁻¹ := by
    apply inv_anti₀ (Real.sqrt_pos.2 (radialDyad_pos j))
    exact Real.sqrt_le_sqrt ((le_div_iff₀ hm).2 (by simpa only [mul_comm] using hj.2))
  let price := (stage j : ℝ)^(-3/4 : ℝ)
  have hOn (n : ℕ) : ∀ᵐ u ∂volume, completedSectors.wave n v u ≠ 0 →
      outerSubtractionEligible c visible (r j) price u ∧
        Body.energy c u ∈ Icc (r j / 16) (16 * r j) := by
    by_cases hn : n ≤ N
    · have hCount : (n : ℝ) ≤ cap * (r j)^2 := calc
        _ ≤ (N : ℝ) := by exact_mod_cast hn
        _ ≤ K * d^2 := hN
        _ ≤ K * ((8*c.mass) * r j)^2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans hd) hScale 2) hK.le
        _ = _ := by simp only [cap, mul_pow, mul_assoc]
      have hWave := energy_wave (base c)
        (show MeasurableSet (newtonColourBand d 10) from measurableSet_Icc) n v
      rw [hFix] at hWave
      filter_upwards [hWave, hSoft n] with u hWave hSoft
      intro hNonzero
      have hEnergy : (freeTotal c.hbar u).1 ∈ newtonColourBand d 10 := by
        by_contra h
        exact hNonzero (hWave.trans (ite_eq_right h))
      rw [reached_prefix_energy_eq] at hEnergy
      change d - 10 * (d/1000) ≤ c.mass * Body.energy c u ∧
        c.mass * Body.energy c u ≤ d + 10 * (d/1000) at hEnergy
      have hBody : Body.energy c u ∈ Icc (r j / 16) (16 * r j) :=
        ⟨(mul_le_mul_iff_right₀ hm).mp (by linarith only [hd, hj.2, hEnergy.1]),
          (mul_le_mul_iff_right₀ hm).mp (by linarith only [hd, hj.1, hEnergy.2])⟩
      exact ⟨hEligible (r j) hDyad (hLate j hIndex) u hBody hCount
        (fun i => (hSoft hNonzero i).trans hFrequency), hBody⟩
    · filter_upwards [(finiteCount_iff (x := base c) N v).mp hv n (Nat.lt_of_not_ge hn)]
        with u hu hNonzero
      exact (hNonzero hu).elim
  constructor
  · apply completedSectors.ext
    intro n
    filter_upwards [(outerSubtractionObservable c visible (r j) price).spectral_event
      completedSectors {1} (measurableSet_singleton 1) n v, hOn n] with u hGuard hOn
    refine hGuard.trans ?_
    rw [outerSubtraction_mem]
    by_cases h : completedSectors.wave n v u = 0
    · rw [h, ite_self]
    · exact ite_eq_left (hOn h).1
  · apply completedSectors.ext
    intro n
    filter_upwards [middle_wave c visible stage j n v, hOn n] with u hMiddle hOn
    refine hMiddle.trans ?_
    by_cases h : completedSectors.wave n v u = 0
    · rw [h, ite_self]
    · exact ite_eq_left (hOn h)

end QG.Scalar.Laboratory
