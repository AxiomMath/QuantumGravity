import QG.Scalar.Integration.LocalTests.RegisteredHitRestrict

/-! Uniform one-leg localization on compact sets and orthogonality of the cuts. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical InnerProductSpace Topology

namespace QG.Scalar.Integration.RegisteredNearby

open ScalarModel

set_option autoImplicit false

private theorem hitLp_sub_ae {Z : Type*} [MeasurableSpace Z] {μ : Measure Z}
    {S : Set Z} {u v : Lp ℂ 2 μ} (hv : ⇑v =ᵐ[μ] S.indicator ⇑u) :
    ⇑(u - v) =ᵐ[μ] Sᶜ.indicator ⇑u := by
  filter_upwards [Lp.coeFn_sub u v, hv] with z hsub hcut
  rw [hsub, Pi.sub_apply, hcut]
  by_cases hz : z ∈ S <;> simp [hz]

private theorem hitMask_pythagoras {Z ι : Type*} [MeasurableSpace Z] [Fintype ι]
    {μ : Measure Z} {S : Set Z} (u v : PiLp 2 (fun _ : ι => Lp ℂ 2 μ))
    (hv : ∀ i, ⇑(v i) =ᵐ[μ] S.indicator ⇑(u i)) :
    ‖u - v‖ ^ 2 + ‖v‖ ^ 2 = ‖u‖ ^ 2 := by
  have hOrth : ⟪u - v, v⟫_ℂ = 0 := by
    rw [PiLp.inner_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hSub : ⇑((u - v) i) =ᵐ[μ] Sᶜ.indicator ⇑(u i) := hitLp_sub_ae (hv i)
    rw [L2.inner_def]
    calc
      _ = ∫ _ : Z, (0 : ℂ) ∂μ := by
        apply integral_congr_ae
        filter_upwards [hSub, hv i] with z h₁ h₂
        rw [h₁, h₂]
        by_cases hz : z ∈ S <;> simp [hz]
      _ = 0 := integral_zero _ _
  simpa only [sub_add_cancel, pow_two] using
    (norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (u - v) v hOrth).symm

theorem hitRestrict_pythagoras {n : ℕ} (A : Finset (Fin n)) (R : ℝ) (u : HitTuple n) :
    ‖u - hitRestrict A R u‖ ^ 2 + ‖hitRestrict A R u‖ ^ 2 = ‖u‖ ^ 2 :=
  hitMask_pythagoras u (hitRestrict A R u) (hitRestrict_ae A R u)

private theorem hitLeg_pythagoras (R : ℝ) (u : HitLeg) :
    ‖u - hitLegRestrict R u‖ ^ 2 + ‖hitLegRestrict R u‖ ^ 2 = ‖u‖ ^ 2 :=
  hitMask_pythagoras u (hitLegRestrict R u) (hitLegRestrict_ae R u)

private theorem hitLp_norm_sq {Z : Type*} [MeasurableSpace Z] {μ : Measure Z}
    (u : Lp ℂ 2 μ) : ‖u‖ ^ 2 = ∫ z, ‖u z‖ ^ 2 ∂μ := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def, ← integral_re (L2.integrable_inner u u)]
  exact integral_congr_ae (.of_forall fun z => (norm_sq_eq_re_inner (𝕜 := ℂ) (u z)).symm)

private theorem hitLeg_tail_tendsto (f : HitLeg) :
    Tendsto (fun R : ℝ => ‖f - hitLegRestrict R f‖) atTop (𝓝 0) := by
  have hCoord (s : Component) :
      Tendsto (fun R : ℝ => ‖(f - hitLegRestrict R f) s‖ ^ 2) atTop (𝓝 0) := by
    let C (R : ℝ) : Set Space3 := {z : Space3 | ‖z‖ ≤ R}ᶜ
    let g (z : Space3) : ℝ := ‖f s z‖ ^ 2
    have hMeas (R : ℝ) : MeasurableSet (C R) :=
      (measurableSet_le continuous_norm.measurable measurable_const).compl
    have hInt : Integrable g volume := (Lp.memLp (f s)).integrable_norm_pow (by decide)
    have hNorm (R : ℝ) : ‖(f - hitLegRestrict R f) s‖ ^ 2 = ∫ z, (C R).indicator g z := by
      rw [hitLp_norm_sq]
      apply integral_congr_ae
      have hSub : ⇑((f - hitLegRestrict R f) s) =ᵐ[volume] (C R).indicator ⇑(f s) :=
        hitLp_sub_ae (hitLegRestrict_ae R f s)
      filter_upwards [hSub] with z hz
      rw [hz]
      by_cases h : z ∈ C R <;> simp [h, g]
    simp_rw [hNorm]
    have hDCT : Tendsto (fun R : ℝ => ∫ z, (C R).indicator g z) atTop
        (𝓝 (∫ _ : Space3, (0 : ℝ))) := by
      refine tendsto_integral_filter_of_dominated_convergence g
        (.of_forall fun R => hInt.aestronglyMeasurable.indicator (hMeas R))
        (.of_forall fun R => .of_forall fun z => ?_) hInt (.of_forall fun z => ?_)
      · by_cases h : z ∈ C R
        · rw [indicator_of_mem h, Real.norm_of_nonneg (sq_nonneg _)]
        · rw [indicator_of_notMem h, norm_zero]
          exact sq_nonneg _
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop ‖z‖] with R hR
        exact (indicator_of_notMem (show z ∉ C R from fun h => h hR) g).symm
    simpa only [integral_zero] using hDCT
  have hSq : Tendsto (fun R : ℝ => ‖f - hitLegRestrict R f‖ ^ 2) atTop (𝓝 0) := by
    simp only [PiLp.norm_sq_eq_of_L2]
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun s _ => hCoord s)
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hSq.sqrt

set_option maxHeartbeats 1000000 in
/-- A common large ball captures the specified squared norm of every unit vector
in a compact family of one-leg modes. -/
theorem hitLeg_uniform {K : Set HitLeg} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R : ℝ in atTop, ∀ f ∈ K, ‖f‖ = 1 → 1 - ε ≤ ‖hitLegRestrict R f‖ ^ 2 := by
  let δ := Real.sqrt ε / 2
  have hδ : 0 < δ := half_pos (Real.sqrt_pos.2 hε)
  obtain ⟨S, _, hFinite, hCover⟩ := hK.finite_cover_balls hδ
  have hCenters (u : HitLeg) : ∀ᶠ R : ℝ in atTop, ‖u - hitLegRestrict R u‖ < δ :=
    (hitLeg_tail_tendsto u).eventually_lt_const hδ
  filter_upwards [(eventually_all_finite hFinite).mpr (fun u _ => hCenters u)] with R hR f hf hn
  obtain ⟨u, hu, hClose⟩ := mem_iUnion₂.mp (hCover hf)
  have hContract (v : HitLeg) : ‖v - hitLegRestrict R v‖ ≤ ‖v‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    linarith only [hitLeg_pythagoras R v, sq_nonneg ‖hitLegRestrict R v‖]
  have hTail : ‖f - hitLegRestrict R f‖ ≤ Real.sqrt ε := by
    calc
      _ = ‖(f - u - hitLegRestrict R (f - u)) + (u - hitLegRestrict R u)‖ := by
        congr 1
        rw [map_sub]
        abel
      _ ≤ ‖f - u - hitLegRestrict R (f - u)‖ + ‖u - hitLegRestrict R u‖ := norm_add_le _ _
      _ ≤ ‖f - u‖ + ‖u - hitLegRestrict R u‖ :=
        add_le_add (hContract (f - u)) le_rfl
      _ ≤ Real.sqrt ε := by
        have hd : ‖f - u‖ < Real.sqrt ε / 2 := by
          simpa only [Metric.mem_ball, dist_eq_norm] using hClose
        have huTail : ‖u - hitLegRestrict R u‖ < Real.sqrt ε / 2 := hR u hu
        linarith only [hd, huTail]
  have hSq := (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg ε)).mpr hTail
  rw [Real.sq_sqrt hε.le] at hSq
  have hPyth := hitLeg_pythagoras R f
  rw [hn, one_pow] at hPyth
  linarith only [hSq, hPyth]

end QG.Scalar.Integration.RegisteredNearby
