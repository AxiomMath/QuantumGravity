import QG.ScalarModel.MetricRead
import Mathlib.Analysis.Calculus.BumpFunction.Normed

/-! Mollifiers and positive quadrature on a closed spacetime ball. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology ENNReal

namespace QG.Scalar.Fields
open ScalarModel

theorem mollifier_exists (ρ : ℝ) (hρ : 0 < ρ) : ∃ φ, Mollifier ρ φ := by
  let b : ContDiffBump (0 : Four) := ⟨ρ / 4, ρ / 2, by positivity, by linarith⟩
  refine ⟨b.normed volume, hρ, fun _ => b.contDiff_normed, b.nonneg_normed, ?_,
    b.integral_normed⟩
  rw [b.tsupport_normed_eq]
  exact Metric.closedBall_subset_ball (show ρ / 2 < ρ by linarith)

private theorem sampling_exists (ρ d : ℝ) (hd : 0 < d) (n : ℕ) :
    ∃ a : Sampling n, (∀ j, ‖a.offset j‖ ≤ ρ) ∧
      ∀ (f : Function4) (M : ℝ), Continuous f →
        (∀ x ∈ Metric.closedBall (0 : Four) ρ, ∀ y ∈ Metric.closedBall (0 : Four) ρ,
          dist x y < d → ‖f x - f y‖ ≤ M) →
        ‖(∑ j, a.weight j * f (a.offset j)) -
          ∫ p in Metric.closedBall (0 : Four) ρ, f p‖ ≤
          M * volume.real (Metric.closedBall (0 : Four) ρ) := by
  classical
  let B := Metric.closedBall (0 : Four) ρ
  have hB : IsCompact B := isCompact_closedBall _ _
  obtain ⟨t, htB, ht, hcover⟩ := hB.finite_cover_balls hd
  let _ : Fintype t := ht.fintype
  let ι := Fin (Fintype.card t)
  let e : ι ≃ t := (Fintype.equivFin t).symm
  let z (i : ι) : Four := (e i).val
  let U (i : ι) := B ∩ Metric.ball (z i) d
  let C := disjointed U
  have hz (i : ι) : z i ∈ B := htB (e i).property
  have hsub (i : ι) : C i ⊆ U i := disjointed_subset _ _
  have hCB (i : ι) : C i ⊆ B := (hsub i).trans Set.inter_subset_left
  have hC : (⋃ i, C i) = B := by
    rw [show (⋃ i, C i) = ⋃ i, U i from iUnion_disjointed]
    refine Set.Subset.antisymm (Set.iUnion_subset fun _ => Set.inter_subset_left) ?_
    intro p hp
    obtain ⟨q, hq⟩ := Set.mem_iUnion.mp (hcover hp)
    obtain ⟨hqt, hqp⟩ := Set.mem_iUnion.mp hq
    refine Set.mem_iUnion.mpr ⟨e.symm ⟨q, hqt⟩, hp, ?_⟩
    simpa only [z, Equiv.apply_symm_apply] using hqp
  have hm (i : ι) : MeasurableSet (C i) := by
    rw [show C i = U i ∩ ⋂ j < i, (U j)ᶜ from disjointed_eq_inter_compl _ _]
    have hU j : MeasurableSet (U j) := hB.measurableSet.inter Metric.isOpen_ball.measurableSet
    exact (hU i).inter (MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => (hU j).compl)
  have hdC : Pairwise (fun i j => Disjoint (C i) (C j)) := disjoint_disjointed _
  have hfinite (i : ι) : volume (C i) < ∞ :=
    (measure_mono (hCB i)).trans_lt hB.measure_lt_top
  let w (i : ι) : ℝ := volume.real (C i)
  let P : Finset ι := Finset.univ.filter fun i => 0 < w i
  let eqv : Fin (Fintype.card P) ≃ P := (Fintype.equivFin P).symm
  let a : Sampling n :=
    ⟨Fintype.card P, fun j => z (eqv j), fun j => w (eqv j), n, le_rfl,
      fun j => (Finset.mem_filter.mp (eqv j).property).2⟩
  refine ⟨a, fun j => ?_, fun f M hf hmod => ?_⟩
  · simpa only [a, B, Metric.mem_closedBall, dist_zero_right] using hz (eqv j)
  have hfull : (∑ j, a.weight j * f (a.offset j)) = ∑ i, w i * f (z i) := by
    calc
      _ = ∑ i : P, w i * f (z i) := Fintype.sum_equiv eqv _ _ (fun _ => rfl)
      _ = ∑ i ∈ P, w i * f (z i) := Finset.sum_coe_sort P (fun i => w i * f (z i))
      _ = _ := by
        apply Finset.sum_subset (Finset.subset_univ _)
        intro i _ hi
        have h0 : w i = 0 := le_antisymm
          (le_of_not_gt fun hpos => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩))
          measureReal_nonneg
        rw [h0, zero_mul]
  have hfC (i : ι) : IntegrableOn f (C i) volume :=
    (hf.continuousOn.integrableOn_compact hB).mono_set (hCB i)
  have hsplit : (∫ p in B, f p) = ∑ i, ∫ p in C i, f p := by
    rw [← hC]
    exact integral_iUnion_fintype hm hdC hfC
  have hmass : volume.real B = ∑ i, w i := by
    rw [← hC]
    exact measureReal_iUnion_fintype hdC hm (fun i => (hfinite i).ne)
  change ‖(∑ j, a.weight j * f (a.offset j)) - ∫ p in B, f p‖ ≤ M * volume.real B
  rw [hfull, hsplit, ← Finset.sum_sub_distrib, hmass, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  have hc : Integrable (fun _ : Four => f (z i)) (volume.restrict (C i)) :=
    integrableOn_const (hfinite i).ne
  rw [show w i * f (z i) = ∫ _ in C i, f (z i) from (setIntegral_const _).symm,
    ← integral_sub hc (hfC i)]
  exact norm_setIntegral_le_of_norm_le_const (hfinite i) fun p hp =>
    hmod (z i) (hz i) p (hCB i hp) (by rw [dist_comm]; exact (hsub i hp).2)

theorem quadrature_exists (ρ : ℝ) (_hρ : 0 < ρ) : ∃ A, Quadrature ρ A := by
  let d (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  choose A hA happrox using fun n : ℕ => sampling_exists ρ (d n) (by dsimp [d]; positivity) n
  refine ⟨A, hA, fun f hf => Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
  let B := Metric.closedBall (0 : Four) ρ
  let V := volume.real B
  let η := ε / (V + 1)
  have hV : 0 ≤ V := measureReal_nonneg
  have hVpos : 0 < V + 1 := by positivity
  have hη : 0 < η := div_pos hε hVpos
  have hB : IsCompact B := isCompact_closedBall _ _
  obtain ⟨δ, hδ, hmod⟩ :=
    Metric.uniformContinuousOn_iff.mp (hB.uniformContinuousOn_of_continuous hf.continuousOn)
      η hη
  have hd : Tendsto d atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  filter_upwards [hd.eventually_lt_const hδ] with n hn
  rw [dist_eq_norm]
  refine (happrox n f η hf (fun x hx y hy hxy => ?_)).trans_lt ?_
  · simpa only [dist_eq_norm] using (hmod x hx y hy (hxy.trans hn)).le
  · change η * V < ε
    calc
      _ = ε * V / (V + 1) := by dsimp [η]; ring
      _ < ε := (div_lt_iff₀ hVpos).mpr (by linarith)

end QG.Scalar.Fields
