import QG.Approximation.Regulators.Selected

/-! The true unsubtracted trial ceiling vanishes on removal of the two counts. This also covers the early fallback and all shapes outside the current test box. -/

noncomputable section
open Filter
open scoped Topology InnerProductSpace
namespace QG.Approximation
open ScalarModel QG.Oscillator

variable {c : Constants} {H : Hilbert} {P : WeightedAxes} {Z : Cutoffs.Values H}
    {F : TestLists}

theorem Bands.cap (B : Bands) (c : Constants) (s : Site) :
    let g := (B.permanent c).ref s
    0 ≤ g.κ ∧ g.limit ≤ B.δ (counts s) := by
  let r := (B.input (counts s)).r
  let δ := B.δ (counts s)
  have hδ : 0 < δ := B.pos _
  have hg := bandGap_pos r hδ
  change 0 ≤ bandEnergy r δ ∧ bandEnergy r δ + bandGap r δ / 8 ≤ δ
  refine ⟨mul_nonneg (bandSlope_pos _ hδ).le (by positivity),?_⟩
  refine (add_le_add_right (div_le_self hg.le (by norm_num : (1:ℝ) ≤ 8)) _).trans_eq ?_
  rw [bandEnergy_add_gap,bandSlope,add_comm (r:ℝ) 1,div_mul_cancel₀ _ (by positivity)]

namespace Selected

variable (S : Selected c P Z F)

theorem cap (s : Site) (h : 0 < eligibleAt S.m (counts s)) :
    ((S.bands.permanent c).ref s).limit ≤ (eligibleAt S.m (counts s) : ℝ)⁻¹ := by
  have hlim := (S.bands.cap c s).2.trans (S.test (counts s) h).1
  rw [← countDemand_add h]
  exact hlim.trans (le_add_of_nonneg_right (countDemand _).accuracy.le)

theorem ceilings (bg bs : ℕ) (J : ℕ → ℕ → ℕ) :
    Tendsto (fun i : Setting bg bs J => ((S.bands.permanent c).ref (site i)).limit)
      (Setting.removal bg bs J) (𝓝 0) := by
  have hg : Tendsto (fun i : Setting bg bs J => eligibleAt S.m (counts (site i)))
      (Setting.removal bg bs J) atTop := by
    refine tendsto_atTop.mpr fun k => Setting.eventually_removal.mpr ?_
    obtain ⟨N,hN⟩ := Cutoffs.eligible_cofinal S.m k
    exact ⟨N,fun i => hN i.g i.s⟩
  refine squeeze_zero' (.of_forall fun i => ?_) ?_
    (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hg))
  · exact add_nonneg (S.bands.cap c _).1 (div_nonneg
      ((S.bands.permanent c).ref _).gap.le (by norm_num))
  exact (hg.eventually (eventually_gt_atTop 0)).mono fun _ => S.cap _

end Selected
end QG.Approximation
