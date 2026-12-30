import QG.Scalar.Geometry.MassVariation.MassRaySelectedWeakReduction
import QG.Scalar.Geometry.MassVariation.MassRayAffineRateFields
import QG.Scalar.Geometry.MassVariation.MassRayActualValueCoordinates

/-! Spatial convergence of the exact ADM coordinates on a selected ray. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal Topology
namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical

set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 2048

open private auxValueMap flatMetricValues freeMetricValues freeMetricValues_bounded values_affine from
  QG.Scalar.Geometry.MassVariation.MassRayActualValueCoordinates
open private freeMassRate_spatialJetMemLp_two rateDirection_eq_sum from
  QG.Scalar.Geometry.MassVariation.MassRayAffineRateFields
open private spatialJetMemLp_three_of_two from QG.Scalar.Geometry.MassVariation.MassRayDensitySpatialJets
open private baseCoords_continuous from QG.Scalar.Geometry.Dirichlet.PerturbNearby

private theorem rateCoordinates_norm_le_sum (Z : RateCoordinates) :
    ‖Z‖ ≤ ∑ i : RateIndex, ‖(DensityRates.ofCoords Z).entry i‖ := by
  let S := ∑ i : RateIndex, ‖(DensityRates.ofCoords Z).entry i‖
  have hs : 0 ≤ S := Finset.sum_nonneg fun i _ => norm_nonneg _
  have hbound (i : RateIndex) : ‖(DensityRates.ofCoords Z).entry i‖ ≤ S :=
    Finset.single_le_sum (fun j _ => norm_nonneg _) (Finset.mem_univ i)
  change ‖Z‖ ≤ S
  simp only [Prod.norm_def, max_le_iff]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · apply (pi_norm_le_iff_of_nonneg hs).2
    intro k
    apply (pi_norm_le_iff_of_nonneg hs).2
    intro i
    exact (pi_norm_le_iff_of_nonneg hs).2 fun j => hbound (.inl (k,i,j))
  · apply (pi_norm_le_iff_of_nonneg hs).2
    intro i
    exact (pi_norm_le_iff_of_nonneg hs).2 fun j => hbound (.inr (.inl (i,j)))
  · exact hbound (.inr (.inr (.inl ())))
  · exact (pi_norm_le_iff_of_nonneg hs).2 fun i => hbound (.inr (.inr (.inr (.inl i))))
  · exact (pi_norm_le_iff_of_nonneg hs).2 fun i => hbound (.inr (.inr (.inr (.inr (.inl i)))))
  · apply (pi_norm_le_iff_of_nonneg hs).2
    intro i
    exact (pi_norm_le_iff_of_nonneg hs).2 fun j => hbound (.inr (.inr (.inr (.inr (.inr (i,j))))))

private theorem rateCoordinates_diff_entry (D E : DensityRates) (i : RateIndex) :
    (DensityRates.ofCoords (D.coords - E.coords)).entry i = D.entry i - E.entry i := by
  rcases i with ⟨k,i,j⟩ | ⟨i,j⟩ | ⟨⟩ | i | i | ⟨i,j⟩ <;> rfl

private theorem lpNorm_rateCoordinates_sub_le {D E : Space3 → DensityRates}
    (hD : MemLp (fun x => (D x).coords) 3 volume)
    (hE : MemLp (fun x => (E x).coords) 3 volume) :
    lpNorm ((fun x => (D x).coords) - fun x => (E x).coords) 3 volume ≤
      ∑ i : RateIndex, lpNorm ((fun x => (D x).entry i) - fun x => (E x).entry i) 3 volume := by
  let F := (fun x => (D x).coords) - fun x => (E x).coords
  let G (i : RateIndex) := (fun x => (D x).entry i) - fun x => (E x).entry i
  have hF : MemLp F 3 volume := hD.sub hE
  have hG (i : RateIndex) : MemLp (G i) 3 volume := by
    rw [show G i = (fun x => (DensityRates.ofCoords (F x)).entry i) from
      funext fun x => (rateCoordinates_diff_entry (D x) (E x) i).symm]
    rcases i with ⟨k,i,j⟩ | ⟨i,j⟩ | ⟨⟩ | i | i | ⟨i,j⟩
    · exact hF.fst.eval k |>.eval i |>.eval j
    · exact hF.snd.fst.eval i |>.eval j
    · exact hF.snd.snd.fst
    · exact hF.snd.snd.snd.fst.eval i
    · exact hF.snd.snd.snd.snd.fst.eval i
    · exact hF.snd.snd.snd.snd.snd.eval i |>.eval j
  have hsum := memLp_finsetSum' Finset.univ (fun i _ => (hG i).norm)
  calc
    lpNorm F 3 volume ≤ lpNorm (∑ i : RateIndex, fun x => ‖G i x‖) 3 volume := by
      apply lpNorm_mono_real hsum
      intro x
      rw [Finset.sum_apply]
      simpa only [G, F, Pi.sub_apply, rateCoordinates_diff_entry] using rateCoordinates_norm_le_sum (F x)
    _ ≤ ∑ i : RateIndex, lpNorm (G i) 3 volume := by
      simpa only [lpNorm_norm (hG _).aestronglyMeasurable] using
        (lpNorm_sum_le (fun i (_ : i ∈ Finset.univ) => (hG i).norm) (by norm_num : (1 : ℝ≥0∞) ≤ 3))

/-- The exact ADM values converge uniformly in space when the auxiliary
values converge uniformly, and the full ADM rates converge in spatial
L³ when all auxiliary gradients converge in L³. -/
theorem canonical_coordinates_tendsto_of_auxiliary
    {y w : Amp} {a : Aux} {b : ℝ → Aux} (hy : SmoothEnergy y) (hw : SmoothEnergy w)
    (ha : Energy.Stationary units y 0 a)
    (hb : ∀ᶠ s in 𝓝 (0 : ℝ), Energy.Stationary units (y+s • w) 0 (b s))
    (hL₀ : MemLp (fun x => (baseDensityRates units y a x).coords) 3 volume)
    (hL : ∀ᶠ s in 𝓝 (0 : ℝ), MemLp (fun x => (baseDensityRates units (y+s • w) (b s) x).coords) 3 volume)
    (hvalues : ∀ q : AuxiliarySlot, ∀ ε > (0 : ℝ), ∀ᶠ s in 𝓝 (0 : ℝ), ∀ x,
      ‖auxiliarySlot (b s) q x - auxiliarySlot a q x‖ < ε)
    (hgrad : ∀ q : AuxiliarySlot, ∀ i : Axis, Tendsto (fun s : ℝ => lpNorm
      (partialD (auxiliarySlot (b s) q) i - partialD (auxiliarySlot a q) i) 3 volume) (𝓝 0) (𝓝 0))
    (hgradLp : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ q : AuxiliarySlot, ∀ i : Axis,
      MemLp (partialD (auxiliarySlot (b s) q) i - partialD (auxiliarySlot a q) i) 3 volume) :
    let V (s : ℝ) (x : Space3) := (baseDensityValues units (y+s • w) (b s) x).coords
    let V₀ (x : Space3) := (baseDensityValues units y a x).coords
    let D (s : ℝ) (x : Space3) := (baseDensityRates units (y+s • w) (b s) x).coords
    let D₀ (x : Space3) := (baseDensityRates units y a x).coords
    (∀ ε > (0 : ℝ), ∀ᶠ s in 𝓝 (0 : ℝ), ∀ x, ‖V s x - V₀ x‖ < ε) ∧
      Tendsto (fun s => lpNorm (D s-D₀) 3 volume) (𝓝 0) (𝓝 0) := by
  intro V V₀ D D₀
  constructor
  · intro ε hε
    obtain ⟨M,hM,hfree⟩ := freeMetricValues_bounded hw
    let C := M + ‖auxValueMap‖ + 1
    have hC : 0 < C := by dsimp only [C]; positivity
    let δ := ε / C
    have hδ : 0 < δ := div_pos hε hC
    have he : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ q : AuxiliarySlot, ∀ x,
        ‖auxiliarySlot (b s) q x - auxiliarySlot a q x‖ < δ :=
      (Filter.eventually_all.2 fun q => hvalues q δ hδ)
    filter_upwards [he, Metric.ball_mem_nhds (0 : ℝ) hδ] with s hs ht x
    have htt : ‖s‖ ≤ δ := (show ‖s‖ < δ by
      simpa only [Metric.mem_ball, dist_zero_right] using ht).le
    have hV := values_affine hy hw (fun _ => b s) s x
    have hV₀ := values_affine hy hw (fun _ => a) 0 x
    change V s x = _ at hV
    have h₀ : V₀ x = flatMetricValues + freeMetricValues y x +
        auxValueMap (fun q => auxiliarySlot a q x) := by
      simpa only [zero_smul, add_zero] using hV₀
    rw [hV, h₀, add_sub_add_comm, add_sub_cancel_left, ← map_sub]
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
  · let R (s : ℝ) (i : RateIndex) : Function3 := fun x =>
      (baseDensityRates units (y+s • w) (b s) x).entry i
    let R₀ (i : RateIndex) : Function3 := fun x => (baseDensityRates units y a x).entry i
    let G (s : ℝ) (l : AuxiliarySlot × Axis) :=
      partialD (auxiliarySlot (b s) l.1) l.2 - partialD (auxiliarySlot a l.1) l.2
    let P (i : RateIndex) := freeMassRate w i
    have hcoord : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ i, R s i - R₀ i =
        s • P i + ∑ l : AuxiliarySlot × Axis, rateGradientEntry l i • G s l := by
      filter_upwards [hb] with s hs i
      have hys : SmoothEnergy (y+s • w) := fun m => x_add (hy m) (x_smul s (hw m))
      have hR : R s i = freeMassRate (y+s • w) i + fun x => (densityRatesDirection (b s) x).entry i :=
        funext (baseDensityRates_eq_free_add hys (fun f hf => ((hs.regular f hf).1 1).differentiable one_ne_zero) i)
      have hR₀ : R₀ i = freeMassRate y i + fun x => (densityRatesDirection a x).entry i :=
        funext (baseDensityRates_eq_free_add hy (fun f hf => ((ha.regular f hf).1 1).differentiable one_ne_zero) i)
      have hF : freeMassRate (y+s • w) i = freeMassRate y i + s • P i :=
        funext (freeMassRate_affine hy hw s i)
      rw [hR, hR₀, hF, rateDirection_eq_sum, rateDirection_eq_sum]
      simp only [G, smul_sub, Finset.sum_sub_distrib]
      abel
    have hP (i : RateIndex) : MemLp (P i) 3 volume :=
      (spatialJetMemLp_three_of_two (freeMassRate_spatialJetMemLp_two hw i)).memLp []
    have hR (i : RateIndex) : Tendsto (fun s => lpNorm (R s i - R₀ i) 3 volume) (𝓝 0) (𝓝 0) := by
      let B (s : ℝ) := ‖s‖ * lpNorm (P i) 3 volume +
        ∑ l : AuxiliarySlot × Axis, ‖rateGradientEntry l i‖ * lpNorm (G s l) 3 volume
      have hB : Tendsto B (𝓝 0) (𝓝 0) := by
        have h₁ := (continuous_norm.continuousAt (x := (0 : ℝ))).tendsto.mul_const (lpNorm (P i) 3 volume)
        have h₂ := tendsto_finsetSum Finset.univ (fun (l : AuxiliarySlot × Axis) _ =>
          (hgrad l.1 l.2).const_mul ‖rateGradientEntry l i‖)
        simpa only [B, norm_zero, zero_mul, mul_zero, Finset.sum_const_zero, add_zero] using h₁.add h₂
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hB
        (.of_forall fun _ => lpNorm_nonneg) ?_
      filter_upwards [hcoord,hgradLp] with s hs hG
      rw [hs i]
      refine (lpNorm_add_le ((hP i).const_smul s) (by norm_num)).trans ?_
      refine add_le_add ?_ ?_
      · rw [lpNorm_const_smul, coe_nnnorm]
      · refine (lpNorm_sum_le (fun l _ => (hG l.1 l.2).const_smul _) (by norm_num)).trans ?_
        simp only [lpNorm_const_smul, coe_nnnorm, le_refl]
    have hs := tendsto_finsetSum Finset.univ (fun i _ => hR i)
    simp only [Finset.sum_const_zero] at hs
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hs
      (.of_forall fun _ => lpNorm_nonneg) ?_
    filter_upwards [hL] with s hs
    exact lpNorm_rateCoordinates_sub_le hs hL₀

/-- The normalized selected order-six chart supplies all coordinate
regularity required by the secant multiplier. Strong convergence of
its actual physical gradients is the remaining convergence premise. -/
theorem onBranch_canonical_coordinates_tendsto_of_weakGradient
    {y w : Amp} {a : Aux} {d : ℝ} {B : ℕ → ℝ} {solve : Amp → Aux}
    (hbranch : Canonical.BH.onBranch y a 6 d B solve) (hd : 0 < d)
    (hy : SmoothEnergy y) (hw : SmoothEnergy w) (hn : xNorm 6 w ≤ 1)
    (hgrad : ∀ q : AuxiliarySlot, ∀ i : Axis, Tendsto (fun s : ℝ => lpNorm (partialD
      (auxiliarySlot (solve (y+s • w)) q - auxiliarySlot a q) i) 2 volume) (𝓝 0) (𝓝 0)) :
    let V (s : ℝ) (x : Space3) := (baseDensityValues units (y+s • w) (solve (y+s • w)) x).coords
    let V₀ (x : Space3) := (baseDensityValues units y a x).coords
    let D (s : ℝ) (x : Space3) := (baseDensityRates units (y+s • w) (solve (y+s • w)) x).coords
    let D₀ (x : Space3) := (baseDensityRates units y a x).coords
    (Continuous V₀ ∧ Continuous D₀ ∧ MemLp D₀ 3 volume) ∧
      (∀ᶠ s in 𝓝 (0 : ℝ), Continuous (V s) ∧ Continuous (D s) ∧ MemLp (D s) 3 volume) ∧
      (∀ ε > (0 : ℝ), ∀ᶠ s in 𝓝 (0 : ℝ), ∀ x, ‖V s x - V₀ x‖ < ε) ∧
      Tendsto (fun s => lpNorm (D s-D₀) 3 volume) (𝓝 0) (𝓝 0) := by
  intro V V₀ D D₀
  let I := Metric.ball (0 : ℝ) d
  let b (s : ℝ) := solve (y+s • w)
  have hs₀ : (0 : ℝ) ∈ I := Metric.mem_ball_self hd
  have he₀ : b 0 = a := by simp [b, hbranch.1]
  have hY (s : ℝ) : SmoothEnergy (y+s • w) := fun m => x_add (hy m) (x_smul s (hw m))
  have hnear (s : ℝ) (hs : s ∈ I) : xNorm 6 (y + s • w - y) < d := by
    rw [add_comm y, add_sub_cancel_right, xNorm_smul s (hw 6)]
    have hs' : |s| < d := by simpa only [I, Metric.mem_ball, Real.dist_eq, sub_zero] using hs
    exact (mul_le_mul_of_nonneg_left hn (abs_nonneg s)).trans_lt (by simpa only [mul_one] using hs')
  have hstat (s : ℝ) (hs : s ∈ I) : Energy.Stationary units (y+s • w) 0 (b s) :=
    (hbranch.2 _ (hY s) (hnear s hs)).1
  have hsmall (s : ℝ) (hs : s ∈ I) : SmallBranch.smallAux (SmallBranch.auxNorm (b s) + 1) (b s) :=
    ⟨onBranch_memLp_derivative hbranch (hY s) (hnear s hs), lt_add_one _⟩
  obtain ⟨_,_,hLp⟩ := baseDensityRates_lpNorm_three units
  have hD (s : ℝ) (hs : s ∈ I) : MemLp (D s) 3 volume :=
    (hLp _ _ _ (hY s) (hstat s hs) (hsmall s hs)).1
  have hD₀ : MemLp D₀ 3 volume := by
    have h := hD 0 hs₀
    change MemLp (fun x => (baseDensityRates units (y+0 • w) (b 0) x).coords) 3 volume at h
    simpa only [D₀, zero_smul, add_zero, he₀] using h
  have ha : Energy.Stationary units y 0 a := by
    simpa only [zero_smul, add_zero, he₀] using hstat 0 hs₀
  obtain ⟨_,_,hGLp⟩ := auxField_pointwise_l3_auxNorm
  have hG (s : ℝ) (hs : s ∈ I) (q : AuxiliarySlot) (i : Axis) :
      MemLp (partialD (auxiliarySlot (b s) q) i) 3 volume :=
    ((hGLp (hstat s hs) (hsmall s hs) _ (auxiliarySlot_mem _ q)).2 i).1
  have hG₀ (q : AuxiliarySlot) (i : Axis) : MemLp (partialD (auxiliarySlot a q) i) 3 volume :=
    he₀ ▸ hG 0 hs₀ q i
  have hI : ∀ᶠ s in 𝓝 (0 : ℝ), s ∈ I := Metric.ball_mem_nhds (0 : ℝ) hd
  obtain ⟨hV₀c,hD₀c⟩ := baseCoords_continuous ha hy
  refine ⟨⟨hV₀c,hD₀c,hD₀⟩,hI.mono (fun s hs => ?_),?_⟩
  · obtain ⟨hVc,hDc⟩ := baseCoords_continuous (hstat s hs) (hY s)
    exact ⟨hVc,hDc,hD s hs⟩
  · have H (q : AuxiliarySlot) :=
      onBranch_value_and_rate_convergence_of_weakGradient hbranch hd hy hw hn q (hgrad q)
    exact canonical_coordinates_tendsto_of_auxiliary hy hw ha (hI.mono fun s => hstat s) hD₀
      (hI.mono fun s => hD s) (fun q => (H q).1) (fun q => (H q).2)
      (hI.mono fun s hs q i => (hG s hs q i).sub (hG₀ q i))

end QG.Scalar.Geometry.Dirichlet
