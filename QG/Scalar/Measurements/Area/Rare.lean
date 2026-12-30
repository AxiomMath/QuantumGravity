import QG.Scalar.Measurements.Area.Divided
import QG.Scalar.Measurements.Area.Focus
import QG.Scalar.Measurements.Area.Enclosures.Charge
import QG.Scalar.Measurements.Area.Focusing.AreaFocusingCanonicalSourced

/-! From the two physical relative estimates to the canonical rare-prior law. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal Topology

namespace QG.Scalar.Measurements.Area

open ScalarModel ScalarModel.Null Boson Canonical.Null Canonical.AreaSource

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {I : Band} (w : Field x) (B : FlatInverse e Barriers.modes I)
    (S : Set Species) (Y : Profile)

/-- The upper estimate uses the displaced column against the true blank. -/
def GroundCostUpper : Prop :=
  ∀ j : ℕ, ∃ C > (0 : ℝ), ∀ᶠ L in atTop, ∀ σ ω,
    displaced w B L Y σ → (∀ A, ω.read A = ev x.o A) →
    intervalCost (intervalAlgebra w B S L) σ ω ≤ ENNReal.ofReal
      (2*Real.pi/c.hbar * modular I Y + C * (1+Real.log L)^(-(j:ℤ)))

/-- The lower comparison uses a single binary mixture, uniformly down
to arbitrarily small positive prior. -/
def MixedCostLower : Prop :=
  ∀ a₀ > (0 : ℝ), ∀ j : ℕ, ∃ C > (0 : ℝ), ∀ᶠ L in atTop, ∀ p ∈ Ioc 0 (L^(-a₀)),
    ∀ σ ρ, displaced w B L Y σ →
    (∀ A, ρ.read A = ((1-p : ℝ) : ℂ) * ev x.o A + (p : ℂ) * σ.read A) →
    ENNReal.ofReal (2*Real.pi/c.hbar * modular I Y - C * (1+Real.log L)^(-(j:ℤ))) ≤
      intervalCost (intervalAlgebra w B S L) σ ρ

variable {w B S Y}

/-- Keep the same price and hidden letter for all powers and all priors.
The relative comparison is made before dividing the mutual information. -/
theorem hiddenLetter_divided (fixed : FixedMenus w B) (hY : smoothList Y I.range)
    (hne : Y ≠ 0) (hS : chosen S Y) (high : GroundCostUpper w B S Y)
    (low : MixedCostLower w B S Y) :
    ∃ s : ℝ → ℝ → ℝ, ∃ d : ℝ → ℝ,
      (∀ L > (0 : ℝ), hiddenLetter w B S Y L (s L) (d L) ∧
        HasDerivWithinAt (s L) (d L) (Ici 0) 0) ∧
      Tendsto d atTop (𝓝 (2 * Real.pi / c.hbar * modular I Y)) ∧
      DividedBounds s (2 * Real.pi / c.hbar * modular I Y) := by
  let _ : Nonempty (State x.H) := ⟨Density.pure x.o (Cutoffs.vacuumNorm x.D)⟩
  have h (L : ℝ) (hL : 0 < L) := hiddenLetter_of_fixedMenus fixed hY hS hL
  choose! σ ω ρ s hs using h
  let d (L : ℝ) := (intervalCost (intervalAlgebra w B S L) (σ L) (ω L)).toReal
  let m := 2 * Real.pi / c.hbar * modular I Y
  have hm : 0 < m := mul_pos (div_pos (by positivity) c.quantum) (QG.Scalar.Laboratory.modular_pos hY hne)
  have hDiv : DividedBounds s m := by
    intro a₀ ha₀ j
    obtain ⟨U, hU, hhi⟩ := high j
    obtain ⟨V, hV, hlo⟩ := low a₀ ha₀ j
    refine ⟨max U V, hU.trans_le (le_max_left _ _), ?_⟩
    filter_upwards [eventually_ge_atTop (1 : ℝ), hhi, hlo] with L hL htop hbot
    intro p hp
    have hpos := zero_lt_one.trans_le hL
    have hp1 : p ≤ 1 := hp.2.trans (Real.rpow_le_one_of_one_le_of_nonpos hL (neg_nonpos.mpr ha₀.le))
    obtain ⟨hd, hω, _, _, _, _, hB⟩ := hs L hpos
    obtain ⟨hρ, hfin, hleft, hright⟩ := hB p ⟨hp.1, hp1⟩
    have hl := hbot p hp _ _ hd (fun A => (hρ A).trans (by rw [hω]))
    let r := (1+Real.log L)^(-(j:ℤ))
    have hr : 0 ≤ r := by
      have := Real.log_nonneg hL
      unfold r
      positivity
    have h₁ : m - V*r ≤ s L p / p :=
      ((ENNReal.ofReal_le_iff_le_toReal hfin).mp hl).trans hleft
    have h₂ : s L p / p ≤ m + U*r := by
      apply hright.trans
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (htop _ _ hd hω)).trans_eq
        (ENNReal.toReal_ofReal (add_nonneg hm.le (mul_nonneg hU.le hr)))
    exact abs_le.mpr ⟨by linarith only [h₁, mul_le_mul_of_nonneg_right (le_max_right U V) hr],
      by linarith only [h₂, mul_le_mul_of_nonneg_right (le_max_left U V) hr]⟩
  refine ⟨s, d, fun L hL => ?_, price_tendsto_of_divided hDiv ?_, hDiv⟩
  · obtain ⟨_, _, _, hhidden, _, hderiv, _⟩ := hs L hL
    exact ⟨hhidden, hderiv⟩
  · intro L hL
    obtain ⟨_, _, _, _, hzero, hderiv, _⟩ := hs L hL
    exact ⟨hzero, hderiv⟩

/-- Sourced focusing and the true charge bound give a common cubic and
inverse-scale constant. The sole asymptotic information costs used here are
the two one-sided interval comparisons. -/
theorem rarePrior_of_intervalCosts (fixed : FixedMenus w B) (hY : B.Admitted Y)
    (hne : Y ≠ 0) (hS : chosen S Y)
    {factors : Factors x} (hAssigned : Assigned x factors) (a : Shear c)
    (T : Sectors x.H) (b : WhiteBasis) (hBoundary : x.θ.boundary = a.boundary T b)
    (upper : ∃ K ≥ (0 : ℝ), ∀ v : x.H.E, (∫⁻ t, ENNReal.ofReal t ∂x.D.energy.law (x.J v)) ≤
      ENNReal.ofReal K * (∫⁻ t, ENNReal.ofReal t ∂x.F.energy.law v))
    (high : GroundCostUpper w B S Y) (low : MixedCostLower w B S Y) :
    RarePrior w B S Y c.G := by
  obtain ⟨source, smooth, jet, hArea, K, hK, rem, hScale⟩ :=
    QG.Scalar.Laboratory.areaSource_focusing_of_admitted_canonical B w hY hS hAssigned a T b hBoundary
  obtain ⟨C, _, hMean⟩ := Physical.displacedMeanBound w B hY hAssigned a T b hBoundary upper
  obtain ⟨s, d, hLetter, hPrice, hDiv⟩ := hiddenLetter_divided fixed hY.1 hne hS high low
  have hf := QG.Scalar.Laboratory.focus_pos hY.1 hne
  have ha : 0 < Canonical.AreaSource.coefficient c I Y := by unfold Canonical.AreaSource.coefficient; positivity [c.gravity]
  have he : 2 * Real.pi / c.hbar * modular I Y / Canonical.AreaSource.coefficient c I Y =
      (4*c.G*c.hbar)⁻¹ * (modular I Y / focus I Y) := by
    unfold Canonical.AreaSource.coefficient
    field_simp [c.quantum.ne', c.gravity.ne', Real.pi_ne_zero, hf.ne']
    ring
  refine ⟨source, smooth, jet, s, d, max K C, hK.trans_le (le_max_left _ _),
    ?_, hLetter, ?_, ?_, fun a₀ ha₀ => ⟨hDiv _ ha₀, ?_⟩⟩
  · filter_upwards [rem] with r hr
    exact hr.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · filter_upwards [hScale, hMean, eventually_gt_atTop (0 : ℝ)] with L hl hm hL
    refine ⟨hl.trans (div_le_div_of_nonneg_right (le_max_left _ _) hL.le), fun σ hσ => ?_⟩
    have inc := div_le_div_of_nonneg_right (le_max_right K C) hL.le
    exact ⟨(hm _ hσ).1.trans (ENNReal.ofReal_le_ofReal inc), (hm _ hσ).2.trans inc⟩
  · rw [← he]
    exact hPrice.div hArea ha.ne'
  · intro ε hε
    rw [← he]
    exact uniform_quotient hDiv ha hArea ha₀ hε

end QG.Scalar.Measurements.Area
