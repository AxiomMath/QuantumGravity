import QG.Approximation.Regulators.TrialStep

/-! Uniform radial costs on a finite collection of occupation levels, used only to choose small scales. The lower bounds still hold on the full core. -/

noncomputable section
open Finset Filter
open scoped Topology InnerProductSpace
namespace QG.Approximation
open ScalarModel QG.Oscillator QG.Geometry

variable {n : ℕ} {hbar : ℝ} {H : Hilbert}

def radialCeiling (hbar : ℝ) (n j l : ℕ) : ℝ :=
  ∑ r ∈ range (l+1), radialEigen hbar n j r

theorem radialCeiling_nonneg (hh : 0 < hbar) (n j l : ℕ) :
    0 ≤ radialCeiling hbar n j l :=
  sum_nonneg fun _ _ => radialEigen_nonneg hh _ _ _

theorem radialCeiling_bound (hh : 0 < hbar) (n j : ℕ) {l r : ℕ} (hr : r ≤ l) :
    radialEigen hbar n j r ≤ radialCeiling hbar n j l :=
  single_le_sum (f := radialEigen hbar n j) (fun _ _ => radialEigen_nonneg hh _ _ _)
    (mem_range.mpr (Nat.lt_succ_of_le hr))

variable (hh : 0 < hbar) (U : H.E ≃ₗᵢ[ℂ] Osc n)

def InBand (l : ℕ) (r : CorePoly n) : Prop :=
  ∀ m ∈ ((polyBasis hh U).repr r).support, level m ≤ l

theorem core_norm_sq (p : CorePoly n) :
    ‖core hh U p‖^2 = ∑ m ∈ ((polyBasis hh U).repr p).support,
      ‖(polyBasis hh U).repr p m‖^2 := by
  simpa only [weight_one, Module.End.one_apply, one_pow, one_mul]
    using weight_norm_sq hh U (fun _ => 1) p

variable {hh U} {k u l j : ℕ} {p : CorePoly n}

theorem InBand.radial_form_le (h : InBand hh U l p) (j : ℕ) :
    quadratic hh U p (radialOp hbar j) ≤ radialCeiling hbar n j l * ‖core hh U p‖^2 := by
  rw [radial_form, core_norm_sq, Finset.mul_sum]
  exact sum_le_sum fun m hm => mul_le_mul_of_nonneg_right
    (radialCeiling_bound hh n j (h m hm)) (sq_nonneg _)

theorem InBand.radial_norm_le (h : InBand hh U l p) (j : ℕ) :
    ‖core hh U (radialOp hbar j p)‖ ≤ radialCeiling hbar n j l * ‖core hh U p‖ := by
  have h0 := radialCeiling_nonneg hh n j l
  apply le_of_sq_le_sq _ (by positivity)
  rw [radialOp, radial_weight hh U, weight_norm_sq, mul_pow, core_norm_sq, Finset.mul_sum]
  exact sum_le_sum fun m hm => mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (radialEigen_nonneg hh _ _ _) (radialCeiling_bound hh _ _ (h _ hm)) 2)
    (sq_nonneg _)

def bandCost (hbar : ℝ) (n k u l : ℕ) : ℝ :=
  (3/2) * ∑ j ∈ Ioc k u, radialCeiling hbar n j l

theorem bandCost_bound {g : Reference hh U} (hg : InBand hh U l g.r) (k u : ℕ) :
    g.cost k u ≤ bandCost hbar n k u l := by
  unfold Reference.cost bandCost
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => ?_) (by norm_num)
  simpa only [g.unit, one_pow, mul_one] using hg.radial_form_le j

theorem small_cost {ε : ℝ} (hε : 0 < ε) (A : ℝ) :
    ∀ᶠ μ in 𝓝[>] (0 : ℝ), μ * A < ε := by
  have ht : Tendsto (fun μ => μ * A) (𝓝[>] (0 : ℝ)) (𝓝 (0*A)) :=
    (continuous_id.mul continuous_const).continuousWithinAt
  exact ht.eventually (gt_mem_nhds (by simpa))

/-- The scale is fixed before both the band vector and the errors vary.
All intermediate costs come from the full added block. -/
theorem uniform_padding (hh : 0 < hbar) (hn : 0 < n) (k u l : ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ μ in 𝓝[>] (0 : ℝ), ∀ (U : H.E ≃ₗᵢ[ℂ] Osc n) (g : Reference hh U),
      InBand hh U l g.r → ∀ T : CoreOp n, g.Trial T →
      quadratic hh U g.r T + ε ≤ g.limit →
      ∀ E : ℕ → CoreOp n, (∀ j ∈ Ioc k u, PairBound hh U j (E j)) →
      ∀ m ∈ Ioc k u, g.StrictTrial (Reference.padded hbar T k m μ E) m
        (μ * ((1/2) * (hbar/2)^m)) := by
  filter_upwards [self_mem_nhdsWithin,small_cost hε (bandCost hbar n k u l)] with μ hμ hc
  intro U g hg T ht ha E hE m hm
  obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hm
  refine ht.padding hn hE hμ ?_ h₁ h₂
  have hb := mul_le_mul_of_nonneg_left (bandCost_bound hg k u)
    (le_of_lt (show 0 < μ from hμ))
  linarith

end QG.Approximation
