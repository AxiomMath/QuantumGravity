import QG.Scalar.Geometry.MassVariation.MassRaySelectedCoordinates

/-! ADM coordinate convergence when only the conformal and longitudinal
fields vary, prior to solving for the lapse and shift. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical

set_option maxHeartbeats 800000
set_option synthInstance.maxSize 2048

open private auxValueMap flatMetricValues freeMetricValues freeMetricValues_bounded values_affine from
  QG.Scalar.Geometry.MassVariation.MassRayActualValueCoordinates
open private freeMassRate_spatialJetMemLp_two rateDirection_eq_sum from
  QG.Scalar.Geometry.MassVariation.MassRayAffineRateFields
open private spatialJetMemLp_three_of_two from QG.Scalar.Geometry.MassVariation.MassRayDensitySpatialJets

/-- The actual ADM values depend continuously in the spatial supremum
norm on the auxiliary values along the free ray. Stationarity is not
needed for this affine identity. -/
theorem canonical_values_tendsto_of_auxiliary {y w : Amp} {a : Aux} {b : ℝ → Aux}
    (hy : SmoothEnergy y) (hw : SmoothEnergy w)
    (hvalues : ∀ q : AuxiliarySlot, ∀ ε > (0 : ℝ), ∀ᶠ s in 𝓝 (0 : ℝ), ∀ x,
      ‖auxiliarySlot (b s) q x - auxiliarySlot a q x‖ < ε) :
    ∀ ε > (0 : ℝ), ∀ᶠ s in 𝓝 (0 : ℝ), ∀ x,
      ‖(baseDensityValues units (y+s • w) (b s) x).coords -
        (baseDensityValues units y a x).coords‖ < ε := by
  intro ε hε
  obtain ⟨M,hM,hfree⟩ := freeMetricValues_bounded hw
  let C := M + ‖auxValueMap‖ + 1
  have hC : 0 < C := by dsimp only [C]; positivity
  let δ := ε / C
  have hδ : 0 < δ := div_pos hε hC
  have he := Filter.eventually_all.2 fun q => hvalues q δ hδ
  filter_upwards [he, Metric.ball_mem_nhds (0 : ℝ) hδ] with s hs ht x
  have htt : ‖s‖ ≤ δ := (show ‖s‖ < δ by
    simpa only [Metric.mem_ball, dist_zero_right] using ht).le
  have hV := values_affine hy hw (fun _ => b s) s x
  have hV₀ := values_affine hy hw (fun _ => a) 0 x
  dsimp only at hV hV₀
  simp only [zero_smul, add_zero] at hV₀
  rw [hV, hV₀, add_sub_add_comm, add_sub_cancel_left, ← map_sub]
  have hbnd : ‖(fun q => auxiliarySlot (b s) q x) - fun q => auxiliarySlot a q x‖ ≤ δ :=
    (pi_norm_le_iff_of_nonneg hδ.le).2 fun q => (hs q x).le
  calc
    _ ≤ ‖s • freeMetricValues w x‖ +
        ‖auxValueMap ((fun q => auxiliarySlot (b s) q x) - fun q => auxiliarySlot a q x)‖ :=
      norm_add_le _ _
    _ ≤ δ * M + ‖auxValueMap‖ * δ := by
      rw [norm_smul]
      exact add_le_add (mul_le_mul htt (hfree x) (norm_nonneg _) hδ.le)
        ((auxValueMap.le_opNorm _).trans (mul_le_mul_of_nonneg_left hbnd (norm_nonneg _)))
    _ < ε := by
      have hh : δ * C = ε := div_mul_cancel₀ _ hC.ne'
      dsimp only [C] at hh
      nlinarith only [hh,hδ]

/-- The Lebesgue rate difference is bounded by the corresponding free
rate increment and the finite list of actual auxiliary gradient
differences. This uses the order-one physical formula for the density. -/
theorem canonical_rate_entry_tendsto_of_auxiliary {y w : Amp} {a : Aux} {b : ℝ → Aux}
    (hy : SmoothEnergy y) (hw : SmoothEnergy w)
    (ha : ∀ f ∈ auxFields a, Differentiable ℝ f)
    (hb : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ f ∈ auxFields (b s), Differentiable ℝ f)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hP : ∀ i, MemLp (freeMassRate w i) p volume)
    (hgradLp : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ q : AuxiliarySlot, ∀ i : Axis,
      MemLp (partialD (auxiliarySlot (b s) q) i - partialD (auxiliarySlot a q) i) p volume)
    (hgrad : ∀ q : AuxiliarySlot, ∀ i : Axis, Tendsto (fun s : ℝ => lpNorm
      (partialD (auxiliarySlot (b s) q) i - partialD (auxiliarySlot a q) i) p volume) (𝓝 0) (𝓝 0))
    (i : RateIndex) :
    let R (s : ℝ) (x : Space3) := (baseDensityRates units (y+s • w) (b s) x).entry i
    let R₀ (x : Space3) := (baseDensityRates units y a x).entry i
    (∀ᶠ s in 𝓝 (0 : ℝ), MemLp (R s - R₀) p volume) ∧
      Tendsto (fun s => lpNorm (R s - R₀) p volume) (𝓝 0) (𝓝 0) := by
  intro R R₀
  let G (s : ℝ) (l : AuxiliarySlot × Axis) :=
    partialD (auxiliarySlot (b s) l.1) l.2 - partialD (auxiliarySlot a l.1) l.2
  let P := freeMassRate w i
  have hcoord : ∀ᶠ s in 𝓝 (0 : ℝ), R s - R₀ =
      s • P + ∑ l : AuxiliarySlot × Axis, rateGradientEntry l i • G s l := by
    filter_upwards [hb] with s hs
    have hys : SmoothEnergy (y+s • w) := fun m => x_add (hy m) (x_smul s (hw m))
    have hR : R s = freeMassRate (y+s • w) i + fun x => (densityRatesDirection (b s) x).entry i :=
      funext (baseDensityRates_eq_free_add hys hs i)
    have hR₀ : R₀ = freeMassRate y i + fun x => (densityRatesDirection a x).entry i :=
      funext (baseDensityRates_eq_free_add hy ha i)
    have hF : freeMassRate (y+s • w) i = freeMassRate y i + s • P :=
      funext (freeMassRate_affine hy hw s i)
    rw [hR,hR₀,hF,rateDirection_eq_sum,rateDirection_eq_sum]
    simp only [G,smul_sub,Finset.sum_sub_distrib]
    abel
  constructor
  · filter_upwards [hcoord,hgradLp] with s hs hg
    rw [hs]
    exact ((hP i).const_smul s).add (memLp_finsetSum' _ fun l _ => (hg l.1 l.2).const_smul _)
  · let B (s : ℝ) := ‖s‖ * lpNorm P p volume +
      ∑ l : AuxiliarySlot × Axis, ‖rateGradientEntry l i‖ * lpNorm (G s l) p volume
    have hB : Tendsto B (𝓝 0) (𝓝 0) := by
      have h₁ := (continuous_norm.continuousAt (x := (0 : ℝ))).tendsto.mul_const (lpNorm P p volume)
      have h₂ := tendsto_finsetSum Finset.univ (fun (l : AuxiliarySlot × Axis) _ =>
        (hgrad l.1 l.2).const_mul ‖rateGradientEntry l i‖)
      simpa only [B,norm_zero,zero_mul,mul_zero,Finset.sum_const_zero,add_zero] using h₁.add h₂
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hB
      (.of_forall fun _ => lpNorm_nonneg) ?_
    filter_upwards [hcoord,hgradLp] with s hs hg
    rw [hs]
    refine (lpNorm_add_le ((hP i).const_smul s) hp).trans ?_
    refine add_le_add ?_ ?_
    · rw [lpNorm_const_smul, coe_nnnorm]
    · refine (lpNorm_sum_le (fun l _ => (hg l.1 l.2).const_smul _) hp).trans ?_
      simp only [lpNorm_const_smul, coe_nnnorm, le_refl]

end QG.Scalar.Geometry.Dirichlet
