import QG.Scalar.Scattering.Trees.Expansion.FastTreeEnergy
import QG.Scalar.Scattering.Clustering.FastSplitDates

/-! Decay on a full tree by normalizing all edge weights together. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Scattering

open ScalarModel

/-- Convergent weights with a nonzero limiting energy witness give phase
escape along any positive-infinite scale, almost everywhere on the shell. -/
private theorem fastTree_energy_escape {ι : Type} [Fintype ι] {n : ℕ}
    (Q : ι → Shell n →ₗ[ℝ] Space3) (hs : ∀ i, Function.Surjective (Q i))
    (W : ℕ → ι → ℝ) (w : ι → ℝ) (hW : ∀ i, Tendsto (fun j => W j i) atTop (𝓝 (w i)))
    (hw : ∃ v, (∑ i, w i * ‖Q i v‖) ≠ 0)
    (r : ℕ → ℝ) (hr : Tendsto r atTop atTop) :
    ∀ᵐ k : Shell n ∂volume,
      Tendsto (fun j => r j * ∑ i, W j i * ‖Q i k‖) atTop (cocompact ℝ) := by
  filter_upwards [fastTree_energy_ae Q hs w hw] with k hk
  have hLimit : Tendsto (fun j => ∑ i, W j i * ‖Q i k‖) atTop
      (𝓝 (∑ i, w i * ‖Q i k‖)) :=
    tendsto_finsetSum _ fun i _ => (hW i).mul_const _
  rcases lt_or_gt_of_ne hk with hneg | hpos
  · exact (hr.atTop_mul_neg hneg hLimit).mono_right atBot_le_cocompact
  · exact (hr.atTop_mul_pos hpos hLimit).mono_right atTop_le_cocompact

private theorem fastTree_energy_dilation {ι : Type} [Fintype ι] {n : ℕ}
    (Q : ι → Shell n →ₗ[ℝ] Space3) (hs : ∀ i, Function.Surjective (Q i))
    (W : ℕ → ι → ℝ) (w : ι → ℝ) (hW : ∀ i, Tendsto (fun j => W j i) atTop (𝓝 (w i)))
    (hw : ∃ v, (∑ i, w i * ‖Q i v‖) ≠ 0)
    (r : ℕ → ℝ) (hr : Tendsto r atTop atTop)
    (f : ℕ → Shell n → ℂ) (hf : ∀ j, AEMeasurable (f j) volume)
    {M : Shell n → ℝ} (hM : Integrable M)
    (hbound : ∀ j, ∀ᵐ k ∂volume, ‖f j k‖ ≤ M k)
    (hsub : ∀ s : ℕ → ℕ, StrictMono s → ∃ a : ℕ → ℕ, StrictMono a ∧
      ∃ g : Shell n → ℂ, ∀ᵐ k ∂volume, Tendsto (fun j => f (s (a j)) k) atTop (𝓝 (g k))) :
    Tendsto (fun j => ∫ k, cis (r j * ∑ i, W j i * ‖Q i k‖) * f j k) atTop (𝓝 0) := by
  let e (j : ℕ) (k : Shell n) := r j * ∑ i, W j i * ‖Q i k‖
  have he (j : ℕ) : Measurable (e j) := by
    apply Continuous.measurable
    exact continuous_const.mul (continuous_finsetSum _ fun i _ =>
      continuous_const.mul (Q i).continuous_of_finiteDimensional.norm)
  refine fastSplit_dilation e he ?_ (fastTree_energy_escape Q hs W w hW hw r hr)
    f hf hM hbound hsub
  intro j s hpos k
  simp only [e, map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hpos, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- Diverging weight vectors give oscillatory decay under the nonvanishing
condition on the norm combination of every nonzero weight vector. -/
theorem fastTree_phase {ι : Type} [Fintype ι] {n : ℕ}
    (Q : ι → Shell n →ₗ[ℝ] Space3) (hs : ∀ i, Function.Surjective (Q i))
    (hw : ∀ {w : ι → ℝ}, w ≠ 0 → ∃ v, (∑ i, w i * ‖Q i v‖) ≠ 0)
    (W : ℕ → ι → ℝ) (hW : Tendsto (fun j => ‖W j‖) atTop atTop)
    (f : ℕ → Shell n → ℂ) (hf : ∀ j, AEMeasurable (f j) volume)
    {M : Shell n → ℝ} (hM : Integrable M)
    (hbound : ∀ j, ∀ᵐ k ∂volume, ‖f j k‖ ≤ M k)
    (hsub : ∀ s : ℕ → ℕ, StrictMono s → ∃ a : ℕ → ℕ, StrictMono a ∧
      ∃ g : Shell n → ℂ, ∀ᵐ k ∂volume, Tendsto (fun j => f (s (a j)) k) atTop (𝓝 (g k))) :
    Tendsto (fun j => ∫ k, cis (∑ i, W j i * ‖Q i k‖) * f j k) atTop (𝓝 0) := by
  apply tendsto_of_subseq_tendsto
  intro b hb
  obtain ⟨s, _, hbs⟩ := strictMono_subseq_of_tendsto_atTop hb
  let u := b ∘ s
  let r (j : ℕ) := max 1 ‖W (u j)‖
  let V (j : ℕ) : ι → ℝ := (r j)⁻¹ • W (u j)
  have hrpos (j : ℕ) : 0 < r j := zero_lt_one.trans_le (le_max_left _ _)
  have huNorm : Tendsto (fun j => ‖W (u j)‖) atTop atTop := hW.comp hbs.tendsto_atTop
  have hr : Tendsto r atTop atTop := tendsto_atTop_mono (fun _ => le_max_right _ _) huNorm
  have hUnit : ∀ᶠ j in atTop, ‖V j‖ = 1 := by
    filter_upwards [huNorm.eventually_ge_atTop 1] with j hj
    have hpos : 0 < ‖W (u j)‖ := zero_lt_one.trans_le hj
    dsimp only [V, r]
    rw [max_eq_right hj]
    exact norm_smul_inv_norm (𝕜 := ℝ) (norm_pos_iff.mp hpos)
  have hBall : ∀ᶠ j in atTop, V j ∈ Metric.closedBall (0 : ι → ℝ) 1 := by
    filter_upwards [hUnit] with j hj
    simpa only [Metric.mem_closedBall, dist_zero_right, hj] using (le_rfl : (1 : ℝ) ≤ 1)
  obtain ⟨w, _, a, ha, hV⟩ :=
    (isCompact_closedBall (0 : ι → ℝ) 1).tendsto_subseq' hBall.frequently
  have hwNorm : ‖w‖ = 1 :=
    tendsto_nhds_unique_of_eventuallyEq hV.norm tendsto_const_nhds
      (ha.tendsto_atTop.eventually hUnit)
  have hwNe : w ≠ 0 := by
    intro h
    simp [h] at hwNorm
  have hVcoord (i : ι) : Tendsto (fun j => V (a j) i) atTop (𝓝 (w i)) :=
    ((continuous_apply i).tendsto w).comp hV
  let m := u ∘ a
  have hm : StrictMono m := hbs.comp ha
  have hsubm : ∀ p : ℕ → ℕ, StrictMono p → ∃ q : ℕ → ℕ, StrictMono q ∧
      ∃ g : Shell n → ℂ, ∀ᵐ k ∂volume,
        Tendsto (fun j => f (m (p (q j))) k) atTop (𝓝 (g k)) :=
    fun p hp => hsub (m ∘ p) (hm.comp hp)
  have hDecay := fastTree_energy_dilation Q hs (V ∘ a) w hVcoord (hw hwNe)
    (r ∘ a) (hr.comp ha.tendsto_atTop) (f ∘ m) (fun j => hf (m j)) hM
    (fun j => hbound (m j)) hsubm
  have hPhase (j : ℕ) (k : Shell n) :
      r (a j) * (∑ i, V (a j) i * ‖Q i k‖) = ∑ i, W (m j) i * ‖Q i k‖ := by
    have hRecover : r (a j) • V (a j) = W (m j) := smul_inv_smul₀ (hrpos _).ne' _
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi : r (a j) * V (a j) i = W (m j) i := congrFun hRecover i
    rw [← mul_assoc, hi]
  refine ⟨s ∘ a, ?_⟩
  change Tendsto (fun j => ∫ k, cis (∑ i, W (m j) i * ‖Q i k‖) * f (m j) k) atTop (𝓝 0)
  simpa only [Function.comp_apply, hPhase] using hDecay

end QG.Scalar.Scattering
