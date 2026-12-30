import QG.Cutoffs.WallPowers
import QG.Cutoffs.Adapters

/-! A common pair schedule and a uniform bound for the action of the
first retained jet give a single power comparison on the whole family. -/

noncomputable section
open Filter
namespace QG.Cutoffs
open ScalarModel Oscillator Spectral

variable {Ω : Type} {H : Hilbert} {hbar : ℝ} {hh : 0 < hbar} {n g s : ℕ}
    {U : H.E ≃ₗᵢ[ℂ] Osc n} {q : Approximation.Degrees} {m : ℕ}
    {μ : ℕ → ℝ} {P : Ω → Expansion n}

theorem familyPowers (T : ∀ θ, PairBounds q m μ hh U (P θ))
    (θ₀ : Ω) (hn : 0 < n) (b : Series) {M : ℝ} (hM : 0 ≤ M)
    (hb : ∃ B : ℝ, 0 ≤ B ∧ ∀ θ, (RadialTests.ofBlocks (T θ)).Prefix B) (k : ℕ) :
    let R := fun θ => RadialTests.ofBlocks (T θ)
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ i in atTop, ∀ w θ (A : ScalarModel.Oscillator H hbar g s),
      (R θ).Matches b i w A → |1-A.bottom| ≤ M →
      ∀ t : ℝ, 0 ≤ t → t ≤ k →
      let E := A.dyn.energy
      let S := weightSpectrum (occupationBasis hh U) ((R θ₀).axis b i w)
      PowerEstimate E S t t C ∧ PowerEstimate S E t t C ∧
      (E.power t).domain = (S.power t).domain ∧
      IsGraphCore (E.power t) (Set.range (core hh U)) := by
  intro R
  obtain ⟨B,hB,hp⟩ := hb
  obtain ⟨a,ha,hD⟩ := (R θ₀).contribution hn 0
  obtain ⟨c,hc,hx⟩ := absorb_power (R θ₀).K (add_nonneg hB zero_le_one) ha
    (show (0:ℝ) < 1/4 by norm_num)
  obtain ⟨L,hL,hlog⟩ := (R θ₀).logarithms hn b
  have hcost : 1 ≤ (R θ₀).comparisonCost c M := le_max_left _ _
  have hfirst : 0 ≤ B / a := div_nonneg hB ha.le
  let F := radialBands (R θ₀).K n hfirst hL.le
  obtain ⟨C,hC,h⟩ := F.powers hcost k
  refine ⟨C,hC,?_⟩
  filter_upwards [hlog,eventually_gt_atTop 0] with i hi hi' w θ A he hbottom t ht hk
  have hv := (R θ).initialOf hB (hp θ) (a := a) (c := c) hD hx
  have ho := (R θ).orderOneOf hc ((R θ).throughOf hc hv) M hM b i hi' w A he hbottom
  have hf := (R θ).firstEstimateOf hB (hp θ) ha hD
  have hg := (R θ).envelopeOf hfirst hL.le hf b i hi' w A.bottom (hi w)
  have hl := h A.dyn.positive ho he.columns hg t ht hk
  rw [span_occupationBasis] at hl
  exact hl

end QG.Cutoffs
