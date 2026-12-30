import QG.Approximation.Regulators.FormScale
import QG.Approximation.Regulators.TrialStep

/-! Relative openness of the trial requirements on an enlarged box with a moving unit vector and permanent slope, energy and gap. -/

noncomputable section
open Finset Filter
open scoped Topology InnerProductSpace
namespace QG.Approximation
open ScalarModel QG.Geometry QG.Oscillator

variable {H : Hilbert} {hbar : ℝ} {n k : ℕ} {X : Type*} [TopologicalSpace X]
    {P : X → PhasePoly n} {hh : 0 < hbar} {U : H.E ≃ₗᵢ[ℂ] Osc n}

theorem project_diff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {x y : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (v : E) :
    ‖⟪x,v⟫_ℂ‖ ^ 2 - ‖⟪y,v⟫_ℂ‖ ^ 2 ≤ (2 * ‖x-y‖) * ‖v‖^2 := by
  have hd : ‖⟪x,v⟫_ℂ‖ - ‖⟪y,v⟫_ℂ‖ ≤ ‖x-y‖ * ‖v‖ :=
    (norm_sub_norm_le _ _).trans (by rw [← inner_sub_left]; exact norm_inner_le_norm ..)
  have ha := norm_inner_le_norm (𝕜 := ℂ) x v
  have hb := norm_inner_le_norm (𝕜 := ℂ) y v
  rw [hx,one_mul] at ha
  rw [hy,one_mul] at hb
  rw [sq_sub_sq,mul_comm (_+_)]
  refine (mul_le_mul hd (show ‖⟪x,v⟫_ℂ‖ + ‖⟪y,v⟫_ℂ‖ ≤ 2 * ‖v‖ by linarith)
    (by positivity) (by positivity)).trans_eq ?_
  ring

theorem Reference.floor_change (g h : Reference hh U)
    (hr : h.rate = g.rate) (he : h.κ = g.κ) (hg : h.Δ = g.Δ) (k : ℕ) (p : CorePoly n) :
    h.floor p ≤ g.floor p +
      g.Δ * (2 * ‖core hh U g.r - core hh U h.r‖) *
        quadratic hh U p (weight hh U (powerWeight k)) := by
  have ha := mul_nonneg g.gap.le (mul_nonneg (by norm_num : (0:ℝ) ≤ 2)
    (norm_nonneg (core hh U g.r - core hh U h.r)))
  refine le_trans ?_ (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (floor_units hh U k p) ha))
  unfold floor
  simp only [hr,he,hg]
  refine max_le ((le_max_left _ _).trans (le_add_of_nonneg_right
    (mul_nonneg ha (sq_nonneg _)))) ?_
  refine le_trans ?_ (add_le_add (le_max_right _ _) le_rfl)
  linarith only [mul_le_mul_of_nonneg_left (project_diff g.unit h.unit (core hh U p)) g.gap.le]

theorem trial_neighborhood {r : X → Reference hh U} (hP : SymbolFamily P)
    (hd : ∀ y, (P y).totalDegree ≤ 2*k) (x : X)
    (hr : ∀ y, (r y).rate = (r x).rate) (he : ∀ y, (r y).κ = (r x).κ)
    (hg : ∀ y, (r y).Δ = (r x).Δ)
    (hv : Continuous fun y => core hh U (r y).r)
    (hc : Continuous fun y => quadratic hh U (r y).r (weyl hbar (P y))) {σ : ℝ}
    (ht : (r x).StrictTrial (weyl hbar (P x)) k σ) :
    ∀ᶠ y in 𝓝 x, (r y).Trial (weyl hbar (P y)) := by
  obtain ⟨D,hD,hz,hb⟩ := form_scale hh U hP hd x
  let B := fun y => (r x).Δ * (2 * ‖core hh U (r x).r - core hh U (r y).r‖)
  have hB : Continuous B := continuous_const.mul
    (continuous_const.mul (continuous_const.sub hv).norm)
  have hs : D x + B x < σ := by simpa [B,hz] using ht.pos
  filter_upwards [((hD.add hB).tendsto x).eventually (gt_mem_nhds hs),
    (hc.tendsto x).eventually (gt_mem_nhds ht.cap)] with y hy hy'
  refine ⟨fun p => ?_,?_⟩
  · have hn := le_trans (sq_nonneg _) (floor_units hh U k p)
    have hsmall := mul_le_mul_of_nonneg_right (show D y + B y ≤ σ from hy.le) hn
    unfold B at hsmall
    linarith only [hsmall,(abs_le.mp (hb y p)).2,ht.lower p,
      Reference.floor_change (r x) (r y) (hr y) (he y) (hg y) k p]
  rw [Reference.limit,he,hg]
  exact hy'

end QG.Approximation
