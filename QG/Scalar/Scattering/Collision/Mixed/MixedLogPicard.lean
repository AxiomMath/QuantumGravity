import QG.Scalar.Scattering.Collision.Mixed.MixedLogChart
import QG.Scalar.Scattering.Collision.Mixed.MixedLogCrossing
import QG.Scalar.Scattering.Collision.Mixed.MixedLogUpdateJets

/-! The strict Picard iteration on the common open mass chart. To estimate the
highest derivative we translate the degree j−1 Taylor polynomial at every
active submass. The difference from the original trial is bounded in the
trial metric, so contraction gives the highest-order coefficient directly. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace QG.Scalar.Scattering
open ScalarModel

namespace MixedLogChart
variable {A : CollisionData} {c : Constants} {s : Set ℝ} {F : MixedLogWickFamily A c}
    {T : ℝ} (H : MixedLogChart A c s F) (hs : IsOpen s) (P : RealizedMixedPicard A c T)
    (hT : T ∈ Ioo (0 : ℝ) 1) (hIn : ∀ x, Real.exp x ≤ T → x ∈ s)

include H in
private theorem angular : s ⊆ {y | Real.exp y < min 1 (A.edge / 4)} := by
  intro y hy
  have h := (H.chart y hy).1
  exact h.trans_lt (half_lt_self (lt_min zero_lt_one (by linarith [A.small.2.1])))

include H hs hT hIn in
/-- On the original trial the same family supplies both the dressed angular
ends and the full middle. Above the upper edge the step is identically zero. -/
theorem step_smooth (r : MixedAdjustmentTrial T) (hr : MixedLogRegular r) :
    ContDiff ℝ ∞ (mixedAdjustmentLogProfile (P.step r)) := by
  choose B hB hJets using hr.bounds
  obtain ⟨CE,pE,hEnds⟩ := H.ends B hB
  have hNeg := fun y hy => (H.chart y hy).2
  obtain ⟨D,hMid⟩ := H.prices.exists_middle hNeg hT.1 hT.2 r hr
  obtain ⟨_,_,hCross⟩ := exists_mixedLogCrossing_jets (A := A) (c := c) hNeg CE pE D
  let β := mixedLogLift (mixedAdjustmentLogProfile r)
  let hβ := mixedLogLift_continuousOn hr.1.continuous
  let G := F.group (mixedAdjustmentProfile r)
  let U := mixedLogCrossing A c β hβ G
  have hU : ContDiffOn ℝ ∞ U s :=
    (hCross hs (Subset.refl _) (hEnds hr.test hJets) hMid).1
  have hStep : ContDiffOn ℝ ∞ (mixedAdjustmentLogProfile (P.step r)) s := by
    refine ((mixedLogUpdatePrices A c H.charge).smooth hr.test H.angular hU).congr ?_
    intro x _
    exact P.log_update r hr.test U x rfl
      (F.normalized_crossing_eq P hT.1 r x β hβ G (congrFun (mixedLogLift_eq r) _) rfl)
  rw [contDiff_iff_contDiffAt]
  intro x
  rcases le_or_gt (Real.exp x) T with hx|hx
  · exact hStep.contDiffAt (hs.mem_nhds (hIn x hx))
  · have hzero : mixedAdjustmentLogProfile (P.step r) =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
      (Real.continuous_exp.continuousAt.eventually (Ioi_mem_nhds hx)).mono fun _ hy =>
        (P.step r).property.2 _ hy.le
    exact contDiffAt_const.congr_of_eventuallyEq hzero

private theorem shift_germ {r : MixedAdjustmentTrial T} (hr : MixedLogRegular r)
    (hstrict : ‖r.val‖ < 1) (hT₁ : T < 1) {j : ℕ} (hj : 0 < j) {x : ℝ}
    (hs : IsOpen s) (hx : x ∈ s) :
    ∃ V : Set ℝ, IsOpen V ∧ V ⊆ s ∧ x ∈ V ∧
      ∀ y ∈ V, |y-x| < 1 ∧ ∀ t > 0, |mixedAdjustmentShift r j (y-x) t| ≤ 1 := by
  have hsub : Tendsto (fun y : ℝ => y-x) (𝓝 x) (𝓝 0) := by
    simpa only [sub_self] using
      (show Tendsto (fun y : ℝ => y - x) (𝓝 x) (𝓝 (x - x)) from
        tendsto_id.sub tendsto_const_nhds)
  have hsmall : ∀ᶠ z : ℝ in 𝓝 0, |z| < 1 :=
    continuous_abs.continuousAt.eventually (Iio_mem_nhds (by norm_num : |(0:ℝ)| < 1))
  have he := hsub.eventually (hsmall.and (hr.eventually_shift_bound hT₁ hstrict hj))
  obtain ⟨V,hV,hOpen,hxV⟩ := mem_nhds_iff.mp (inter_mem (hs.mem_nhds hx) he)
  exact ⟨V,hOpen,fun _ hy => (hV hy).1,hxV,fun _ hy => (hV hy).2⟩

include H hs hT in
set_option maxHeartbeats 1600000 in
/-- A smooth germ for each centre, uniformly bounded at order j using
only the first j−1 derivatives, including the zeroth order value. -/
theorem taylor_germ (j : ℕ) (hj : 0 < j) (D : ℝ) (hD : 0 ≤ D) :
    ∃ C ≥ (0 : ℝ), ∀ r : MixedAdjustmentTrial T, ‖r.val‖ < 1 → MixedLogRegular r →
      (∀ i < j, ∀ y, ‖iteratedDeriv i (mixedAdjustmentLogProfile r) y‖ ≤ D) →
      ∀ x ∈ s, ∃ g : ℝ → ℝ, ContDiffAt ℝ j g 0 ∧
        (∀ᶠ h in 𝓝[<] (0 : ℝ), ∀ r' : MixedAdjustmentTrial T,
          (∀ y, mixedAdjustmentLogProfile r' (y+h) = mixedAdjustmentTaylorLog r j h y) →
            mixedAdjustmentLogProfile (P.step r') (x+h) = g h) ∧
        ‖iteratedDeriv j g 0‖ ≤ C := by
  choose Z hZ hTest using mixedTaylorAngular_bound j
  let B (k : ℕ) := D * Z k
  have hB (k : ℕ) : 0 ≤ B k := mul_nonneg hD (hZ k)
  obtain ⟨CE,pE,hEnds⟩ := H.ends B hB
  obtain ⟨Q,hMid⟩ := H.prices.exists_shifted_middle H.charge H.ratio_eq H.mark H.ordinary
    hs H.chart H.integrable j D hD
  obtain ⟨L,hL,hCross⟩ := exists_mixedLogCrossing_jets (A := A) (c := c) (SExit := s)
    (fun y hy => (H.chart y hy).2) CE pE Q
  have hPrice := mixedLogUpdatePrices A c H.charge
  obtain ⟨C,hC,hBound⟩ := hPrice.bound j (B j) (hB j) (L j) (hL j)
  refine ⟨C,hC,?_⟩
  intro r hstrict hr hlow x hx
  obtain ⟨V,hV,hVs,hxV,hgerm⟩ := shift_germ hr hstrict hT.2 hj hs hx
  let f := mixedTaylorAngular r j x
  have hf : MixedLogTest f := mixedTaylorAngular_test hr j x
  have hfB (k i : ℕ) (hi : i ≤ k) : ∀ y, ‖iteratedDeriv i f y‖ ≤ B k :=
    hTest k r hD x (fun l hl => hlow l hl x) i hi
  let β := mixedLogLift f
  let hβ := mixedLogLift_continuousOn hf.smooth.continuous
  let G := fun y : ℝ => F.group (mixedAdjustmentShift r j (y-x)) y
  let U := mixedLogCrossing A c β hβ G
  obtain ⟨hU,hUJ⟩ := hCross hV hVs (hEnds hf hfB) (hMid hT.2 r hr hlow x hx V hV hVs hgerm)
  let g := mixedLogUpdate A c hf U
  have hSmooth : ContDiffOn ℝ ∞ g V := hPrice.smooth hf (hVs.trans H.angular) hU
  refine ⟨fun h => g (x+h),?_,?_,?_⟩
  · have hg : ContDiffAt ℝ j g (x+0) := by
      rw [add_zero]
      exact (hSmooth.of_le (by simp)).contDiffAt (hV.mem_nhds hxV)
    exact hg.comp 0 (contDiffAt_const.add contDiffAt_id)
  · filter_upwards [(mixedTaylorAngular_eq r j x).filter_mono nhdsWithin_le_nhds] with h hh r' hpath
    have he : mixedAdjustmentLogProfile r' (x+h) = f (x+h) := (hpath x).trans hh.1.symm
    have hp : mixedAdjustmentShift r j h = mixedAdjustmentProfile r' := mixedAdjustmentShift_eq r' hpath
    have hG : G (x+h) = F.group (mixedAdjustmentProfile r') (x+h) := by
      simp only [G,add_sub_cancel_left,hp]
    exact P.log_update r' hf U (x+h) he
      (F.normalized_crossing_eq P hT.1 r' (x+h) β hβ G (hh.2.trans (congrFun hp _)) hG)
  · simp only [iteratedDeriv_comp_const_add,add_zero]
    exact hBound hf (hfB j) hV (hVs.trans H.angular) hU x hxV (hUJ j x hxV)

include H hs hT hIn in
/-- Uniform smoothness of the physical fixed point on all positive masses,
including the edge of the adjustment. -/
theorem smooth_fixedPoint (hzero : ‖(P.step 0).val‖ ≤ 1/2) :
    (∀ j : ℕ, ContDiffOn ℝ j (mixedAdjustmentProfile P.contraction.fixedPoint) (Ioi 0)) ∧
    ∀ j, ∃ C ≥ (0 : ℝ), ∀ x,
      ‖iteratedDeriv j (mixedAdjustmentLogProfile P.contraction.fixedPoint) x‖ ≤ C := by
  have hStep := H.step_smooth hs P hT hIn
  refine smooth_mixedAdjustmentProfile_of_strict_picard P.contraction hzero
    (fun r _ hr => hStep r hr) ?_
  intro j hj D hD
  obtain ⟨C,hC,hg⟩ := H.taylor_germ hs P hT j hj D hD
  refine ⟨C,hC,?_⟩
  intro r hstrict hr hlow B hB htop x
  by_cases hx : x ∈ s
  · obtain ⟨g,hg₀,hpath,hgC⟩ := hg r hstrict hr hlow x hx
    exact norm_iteratedDeriv_mixedAdjustment_of_taylor P.contraction r hstrict hr.1 hj hB htop x g
      (contDiff_infty.mp (hStep r hr) j).contDiffAt hg₀ hpath hgC
  · rw [mixedAdjustmentLogProfile_exterior _ _ (lt_of_not_ge (fun he => hx (hIn x he))),norm_zero]
    positivity

end MixedLogChart
end QG.Scalar.Scattering
