import QG.Scalar.BlackHoles.Binding.PrivateRegisters.PrivateTaylor
import QG.Scalar.BlackHoles.Binding.PrivateRegisters.PrivateMovingChart
import QG.Scalar.BlackHoles.Binding.PrivateRegisters.MarkerRows
import QG.Scalar.BlackHoles.Binding.PrivateRegisters.GlobalRowSpans
import QG.Scalar.Fields.Returns.Sharp.SharpVacancyChains
import QG.Canonical.BlackHoles.BodyPlacement

/-! Different fourth-power scales are orthogonal on the actual hard shell supports. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace Topology
open QG.ScalarModel QG.ScalarModel.BH
open QG.Canonical
open QG.Canonical.MovingProduct (Cell)

namespace QG.Scalar.Binding.PrivateScaleApart

open private mid_pos from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingFilling
open PressureFillingPriceChart (price_kappa_pos)

variable {radius : Radius} {c : Constants}

/-- The ordinary-energy window and shifted-marker support of an occupied hard shell. -/
def pattern (p : Body.Calibration radius) (a : Cell) (c : Constants) {n : ℕ}
    (k : Shell n) : Prop :=
  |Body.energy c k - MovingFilling.target p a| ≤ 13 ∧
    (∃ i, Body.marker a.scale true (frequency c (k i)) ≠ 0) ∧
    (∀ i, Body.marker a.scale true (frequency c (k i)) ≠ 0 ∨
      frequency c (k i) ∈ MarkerRows.residualFrequencies a.scale)

private def energyScale (p : Body.Calibration radius) (a : Cell) : ℝ :=
  (Body.kappa p true) ^ (-8 / 3 : ℝ) * a.scale ^ (5 / 3 : ℝ)

private theorem target_eq_rescaled (p : Body.Calibration radius) (a : Cell)
    (ha : 0 < a.scale) :
    MovingFilling.target p a = (a.mid / a.scale) ^ (8 / 3 : ℝ) * energyScale p a := by
  have hκ := price_kappa_pos p true
  have hpow : a.scale ^ (8 / 3 : ℝ) = a.scale * a.scale ^ (5 / 3 : ℝ) := by
    rw [show (8 / 3 : ℝ) = 1 + 5 / 3 by norm_num, Real.rpow_add ha, Real.rpow_one]
  unfold MovingFilling.target energyScale
  rw [Real.div_rpow (mid_pos a).le hκ.le, Real.div_rpow (mid_pos a).le ha.le,
    show (-8 / 3 : ℝ) = -(8 / 3 : ℝ) by ring, Real.rpow_neg hκ.le, hpow]
  field_simp [ha.ne', (Real.rpow_pos_of_pos ha (5 / 3 : ℝ)).ne',
    (Real.rpow_pos_of_pos hκ (8 / 3 : ℝ)).ne']

/-- A fixed error of thirteen around the moving filling target fits inside
the ordinary-energy windows once the common fourth-root floor is large. -/
theorem eventually_energy_window (p : Body.Calibration radius) :
    ∃ first : ℕ, ∀ a : Cell, first ≤ a.scaleIndex → ∀ D : ℝ,
      |D - MovingFilling.target p a| ≤ 13 →
      D ∈ GlobalRowSpans.energyWindow (Body.kappa p true ^ (-8 / 3 : ℝ)) a.scaleIndex := by
  let largeCells := Filter.comap Cell.scaleIndex atTop
  have hratio : Tendsto (fun a : Cell => (a.mid / a.scale) ^ (8 / 3 : ℝ)) largeCells (𝓝 1) := by
    simpa only [Real.one_rpow] using
      PrivateMovingChart.midpoint_div_scale_tendsto.rpow_const (p := (8 / 3 : ℝ))
        (Or.inr (by norm_num))
  have hκ := price_kappa_pos p true
  have hIndex : Tendsto Cell.scaleIndex largeCells atTop := tendsto_comap
  have hIndexReal : Tendsto (fun a : Cell => (a.scaleIndex : ℝ)) largeCells atTop :=
    tendsto_natCast_atTop_atTop.comp hIndex
  have hScaleTop : Tendsto Cell.scale largeCells atTop :=
    (tendsto_pow_atTop (n := 4) (by decide)).comp hIndexReal
  have hscale : Tendsto (energyScale p) largeCells atTop :=
    (tendsto_const_mul_atTop_of_pos (Real.rpow_pos_of_pos hκ (-8 / 3 : ℝ))).mpr
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 5 / 3)).comp hScaleTop)
  have hevent : ∀ᶠ a in largeCells, ∀ D : ℝ,
      |D - MovingFilling.target p a| ≤ 13 →
      D ∈ GlobalRowSpans.energyWindow (Body.kappa p true ^ (-8 / 3 : ℝ)) a.scaleIndex := by
    filter_upwards [hScaleTop.eventually_gt_atTop (0 : ℝ), hscale.eventually_ge_atTop (52 : ℝ),
      hratio.eventually_const_lt (by norm_num : (1 / 2 : ℝ) < 1),
      hratio.eventually_lt_const (by norm_num : (1 : ℝ) < 3 / 2)] with a ha hE hlo hhi
    intro D hD
    have hE₀ : 0 ≤ energyScale p a := by linarith
    have hLower := mul_le_mul_of_nonneg_right hlo.le hE₀
    have hUpper := mul_le_mul_of_nonneg_right hhi.le hE₀
    rw [← target_eq_rescaled p a ha] at hLower hUpper
    obtain ⟨h₁, h₂⟩ := abs_le.mp hD
    simp only [GlobalRowSpans.energyWindow, Set.mem_Icc, mul_assoc]
    change energyScale p a / 4 ≤ D ∧ D ≤ 2 * energyScale p a
    exact ⟨by linarith, by linarith⟩
  obtain ⟨first, hfirst⟩ := eventually_atTop.mp (eventually_comap.mp hevent)
  exact ⟨first, fun a ha => hfirst a.scaleIndex ha a rfl⟩

/-- Distinct large fourth-power scales have disjoint hard shell patterns. -/
theorem eventually_pattern_apart (p : Body.Calibration radius) :
    ∃ first : ℕ, ∀ a a' : Cell, first ≤ a.scaleIndex → first ≤ a'.scaleIndex →
      a.scaleIndex ≠ a'.scaleIndex → ∀ {n : ℕ} (k : Shell n),
      pattern p a c k → pattern p a' c k → False := by
  obtain ⟨first, hWindow⟩ := eventually_energy_window p
  refine ⟨max 1024 first, fun a a' ha ha' hdiff n k h h' => ?_⟩
  have hfloor := (le_max_left 1024 first).trans ha
  have hfloor' := (le_max_left 1024 first).trans ha'
  by_cases hnear : a.scaleIndex ≤ 2 * a'.scaleIndex ∧ a'.scaleIndex ≤ 2 * a.scaleIndex
  · obtain ⟨i, hi⟩ := h.2.1
    rcases h'.2.2 i with hmarker | hresidual
    · have hlabels : (a.scaleIndex, true) ≠ (a'.scaleIndex, true) :=
        fun he => hdiff (congrArg Prod.fst he)
      exact MarkerRows.marker_apart (by omega) (by omega) hnear.1 hnear.2 hlabels hi hmarker
    · exact MarkerRows.marker_not_residual hfloor hfloor' hnear.1 hnear.2 hi hresidual
  · have hC := Real.rpow_pos_of_pos (price_kappa_pos p true) (-8 / 3 : ℝ)
    have hD := hWindow a ((le_max_right 1024 first).trans ha) (Body.energy c k) h.1
    have hD' := hWindow a' ((le_max_right 1024 first).trans ha') (Body.energy c k) h'.1
    by_cases horder : a.scaleIndex ≤ 2 * a'.scaleIndex
    · exact Set.disjoint_left.mp (GlobalRowSpans.energyWindow_disjoint hC
        (show 0 < a.scaleIndex by omega) (show 2 * a.scaleIndex ≤ a'.scaleIndex by omega)) hD hD'
    · exact Set.disjoint_left.mp (GlobalRowSpans.energyWindow_disjoint hC
        (show 0 < a'.scaleIndex by omega) (show 2 * a'.scaleIndex ≤ a.scaleIndex by omega)) hD' hD

private theorem monomial_supported (x : Realized c) {v : x.H.E}
    {test : ∀ n, Shell n → Spins n → Prop} (hv : BodyPlacement.Supported x v test)
    (L : ℝ) {r : ℕ} (β : PrivateTaylor.Moment r) :
    BodyPlacement.Supported x (PrivateTaylor.monomial x L β v) test := by
  intro n
  filter_upwards [PrivateTaylor.monomial_wave x L β n v, hv n] with k hw htest
  intro σ hσ
  apply htest σ
  intro hz
  apply hσ
  rw [hw]
  simp only [Pi.smul_apply, hz, smul_zero]

/-- Distinct large scales stay orthogonal after any two bounded physical
momentum monomials, uniformly in their cut radii and orders. -/
theorem eventually_monomial_orthogonal (p : Body.Calibration radius) (x : Realized c) :
    ∃ first : ℕ, ∀ a a' : Cell, first ≤ a.scaleIndex → first ≤ a'.scaleIndex →
      a.scaleIndex ≠ a'.scaleIndex → ∀ u v : x.H.E,
      BodyPlacement.Supported x u (fun _ k _ => pattern p a c k) →
      BodyPlacement.Supported x v (fun _ k _ => pattern p a' c k) →
      ∀ (L L' : ℝ) {r s : ℕ} (β : PrivateTaylor.Moment r) (γ : PrivateTaylor.Moment s),
        ⟪PrivateTaylor.monomial x L β u, PrivateTaylor.monomial x L' γ v⟫_ℂ = 0 := by
  obtain ⟨first, hApart⟩ := eventually_pattern_apart (c := c) p
  refine ⟨first, fun a a' ha ha' hdiff u v hu hv L L' r s β γ => ?_⟩
  apply QG.Scalar.Fields.inner_eq_zero_of_wave_disjoint
  intro n
  filter_upwards [monomial_supported x hu L β n, monomial_supported x hv L' γ n] with k hku hkv
  intro σ hσ
  by_contra hσ'
  exact hApart a a' ha ha' hdiff k (hku σ hσ) (hkv σ hσ')

end QG.Scalar.Binding.PrivateScaleApart
