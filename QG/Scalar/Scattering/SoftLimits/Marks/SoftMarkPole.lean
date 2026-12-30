import QG.Scalar.Scattering.Trees.Expansion.FastTreeChart
import QG.Scalar.Scattering.Trees.Expansion.FastTreeMajorant

/-! Local square integrability and uniform small-total tails of the shifted pole. -/

noncomputable section

open Filter MeasureTheory Metric Set
open scoped Topology

namespace QG.Scalar.Scattering

open ScalarModel
open private localPole_integrable from QG.Scalar.Fields.Returns.Laws.RareIntegral

/-- The pole at vanishing shifted total momentum. -/
def softMarkPole (z : Space3) (k : Shell 2) : ℝ := 1 + ‖k 0 + k 1 + z‖⁻¹

private def poleDensity (q : Space3) : ℝ := (1 + ‖q‖⁻¹)^2

private theorem poleDensity_measurable : Measurable poleDensity := by
  unfold poleDensity
  fun_prop

private theorem poleDensity_integrable_ball (R : ℝ) :
    IntegrableOn poleDensity (closedBall 0 R) volume := by
  have hPole : IntegrableOn (fun q : Space3 => (‖q‖ ^ 2)⁻¹) (ball 0 (R+1)) volume :=
    (integrable_indicator_iff measurableSet_ball).mp (localPole_integrable (R+1))
  have hPole' := hPole.mono_set (closedBall_subset_ball (lt_add_one R))
  have hOne : IntegrableOn (fun _ : Space3 => (1 : ℝ)) (closedBall 0 R) volume :=
    integrableOn_const measure_closedBall_lt_top.ne
  refine ((hOne.add hPole').const_mul 2).mono' poleDensity_measurable.aestronglyMeasurable
    (.of_forall fun q => ?_)
  change ‖poleDensity q‖ ≤ (2 : ℝ) * (1 + (‖q‖ ^ 2)⁻¹)
  rw [poleDensity, Real.norm_of_nonneg (sq_nonneg _), ← inv_pow]
  nlinarith [sq_nonneg (1 - ‖q‖⁻¹)]

private def poleChart (z : Space3) : Shell 2 ≃ᵐ Space3 × Space3 :=
  (fastTreeChart 0).trans
    (((MeasurableEquiv.piUnique (fun _ : Fin 1 => Space3)).trans
      (MeasurableEquiv.addRight z)).prodCongr (MeasurableEquiv.refl Space3))

private theorem poleChart_apply (z : Space3) (k : Shell 2) :
    poleChart z k = (k 0 + k 1 + z,k 0) := rfl

private theorem poleChart_preserving (z : Space3) :
    MeasurePreserving (poleChart z) volume volume :=
  (((measurePreserving_add_right volume z).comp
    (volume_preserving_piUnique (fun _ : Fin 1 => Space3))).prod
    (MeasurePreserving.id volume)).comp (fastTreeChart_preserving 0)

private theorem poleDensity_integrable_box (R B : ℝ) :
    IntegrableOn (fun y : Space3 × Space3 => poleDensity y.1)
      (closedBall 0 R ×ˢ closedBall 0 B) volume := by
  have hOne : IntegrableOn (fun _ : Space3 => (1 : ℝ)) (closedBall 0 B) volume :=
    integrableOn_const measure_closedBall_lt_top.ne
  change Integrable _ (((volume : Measure Space3).prod (volume : Measure Space3)).restrict
    (closedBall 0 R ×ˢ closedBall 0 B))
  rw [← Measure.prod_restrict]
  simpa only [mul_one] using Integrable.mul_prod (poleDensity_integrable_ball R) hOne

private theorem pole_integrable_preimage (z : Space3) (R B : ℝ) :
    IntegrableOn (fun k => (softMarkPole z k)^2)
      (poleChart z ⁻¹' (closedBall 0 R ×ˢ closedBall 0 B)) volume :=
  ((poleChart_preserving z).integrableOn_comp_preimage (poleChart z).measurableEmbedding).mpr
    (poleDensity_integrable_box R B)

theorem softMarkPole_integrable {K : Set (Shell 2)} (hK : IsCompact K) (z : Space3) :
    IntegrableOn (fun k => (softMarkPole z k)^2) K volume := by
  obtain ⟨R,hR⟩ := hK.isBounded.exists_norm_le
  refine (pole_integrable_preimage z (R+R+‖z‖) R).mono_set ?_
  intro k hk
  have hcoord (i : Fin 2) : ‖k i‖ ≤ R := (norm_le_pi_norm k i).trans (hR k hk)
  rw [mem_preimage, poleChart_apply, mem_prod, mem_closedBall_zero_iff, mem_closedBall_zero_iff]
  exact ⟨(norm_add_le _ _).trans (add_le_add_left
    ((norm_add_le _ _).trans (add_le_add (hcoord 0) (hcoord 1))) _),hcoord 0⟩

private theorem poleDensity_smallBall :
    Tendsto (fun δ : ℝ => ∫ q in closedBall 0 (2*δ), poleDensity q)
      (𝓝[>] 0) (𝓝 0) := by
  let μ : Measure Space3 := volume.restrict (closedBall 0 1)
  have hDensity : Integrable poleDensity μ := poleDensity_integrable_ball 1
  have hDCT : Tendsto (fun δ : ℝ =>
      ∫ q, (closedBall 0 (2*δ)).indicator poleDensity q ∂μ) (𝓝[>] 0) (𝓝 0) := by
    simpa only [integral_zero] using tendsto_integral_filter_of_dominated_convergence
      (F := fun δ q => (closedBall 0 (2*δ)).indicator poleDensity q)
      (f := fun _ => (0 : ℝ)) poleDensity
      (.of_forall fun _ => hDensity.aestronglyMeasurable.indicator measurableSet_closedBall)
      (.of_forall fun δ => .of_forall fun q => by
        by_cases hq : q ∈ closedBall 0 (2*δ)
        · rw [indicator_of_mem hq]
          exact le_of_eq (Real.norm_of_nonneg (show 0 ≤ poleDensity q from sq_nonneg _))
        · rw [indicator_of_notMem hq, norm_zero]
          exact sq_nonneg _)
      hDensity (by
        filter_upwards [ae_restrict_of_ae ((volume : Measure Space3).ae_ne 0)] with q hq
        have hqpos : 0 < ‖q‖ := norm_pos_iff.mpr hq
        have hEventually : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ < ‖q‖ / 2 :=
          nhdsWithin_le_nhds (Iio_mem_nhds (half_pos hqpos))
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hEventually] with δ hδ
        have hOutside : q ∉ closedBall 0 (2*δ) :=
          fun h => (not_le_of_gt (show 2*δ < ‖q‖ by linarith)) (mem_closedBall_zero_iff.mp h)
        exact (indicator_of_notMem hOutside poleDensity).symm)
  refine hDCT.congr' ?_
  have hEventually : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ < 1/2 :=
    nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num))
  filter_upwards [hEventually] with δ hδ
  rw [integral_indicator measurableSet_closedBall]
  change (∫ q, poleDensity q ∂((volume.restrict (closedBall 0 1)).restrict
    (closedBall 0 (2*δ)))) = _
  rw [Measure.restrict_restrict measurableSet_closedBall,
    inter_eq_left.mpr (closedBall_subset_closedBall (by linarith : 2*δ ≤ (1 : ℝ)))]

theorem softMarkPole_tail {K : Set (Shell 2)} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ z : Space3, ‖z‖ ≤ δ →
      (∫ k in K ∩ {k | ‖k 0 + k 1‖ ≤ δ}, (softMarkPole z k)^2) < ε := by
  obtain ⟨R,hR⟩ := hK.isBounded.exists_norm_le
  let B := closedBall (0 : Space3) R
  have hSmall : Tendsto (fun δ : ℝ =>
      (∫ q in closedBall 0 (2*δ), poleDensity q) * volume.real B) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_mul] using poleDensity_smallBall.mul_const (volume.real B)
  filter_upwards [hSmall.eventually_lt_const hε] with δ hδ z hz
  let box : Set (Space3 × Space3) := closedBall 0 (2*δ) ×ˢ B
  have hSub : K ∩ {k | ‖k 0 + k 1‖ ≤ δ} ⊆ poleChart z ⁻¹' box := by
    intro k hk
    have htotal : ‖k 0 + k 1‖ ≤ δ := hk.2
    have hfirst : ‖k 0‖ ≤ R := (norm_le_pi_norm k 0).trans (hR k hk.1)
    rw [mem_preimage, poleChart_apply]
    refine ⟨mem_closedBall_zero_iff.mpr ?_,mem_closedBall_zero_iff.mpr hfirst⟩
    exact (norm_add_le _ _).trans (by linarith)
  refine (setIntegral_mono_set (pole_integrable_preimage z (2*δ) R)
    (.of_forall fun _ => sq_nonneg _) (.of_forall hSub)).trans_lt ?_
  change (∫ k in poleChart z ⁻¹' box, (fun y : Space3 × Space3 => poleDensity y.1)
    (poleChart z k)) < ε
  rw [(poleChart_preserving z).setIntegral_preimage_emb (poleChart z).measurableEmbedding
    (fun y : Space3 × Space3 => poleDensity y.1) box]
  have hProduct := setIntegral_prod_mul (μ := (volume : Measure Space3))
    (ν := (volume : Measure Space3)) poleDensity (fun _ => (1 : ℝ)) (closedBall 0 (2*δ)) B
  simp only [mul_one, setIntegral_const, smul_eq_mul] at hProduct
  exact hProduct.trans_lt hδ

end QG.Scalar.Scattering
