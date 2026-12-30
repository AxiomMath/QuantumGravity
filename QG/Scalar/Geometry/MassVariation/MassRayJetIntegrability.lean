import QG.Scalar.Geometry.MassVariation.MassRaySpatialJetRecovery

/-! Dirichlet L⁶ membership of the time jets follows from their spatial
regularity and the selected chart's L² bounds. -/

noncomputable section
open Filter MeasureTheory Metric Set
open scoped Topology ENNReal NNReal ContDiff

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.Geometry

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 800000

private theorem memLp_of_pointwise_limit_bound {F : ℕ → Function3} {f : Function3}
    {p : ℝ≥0∞} {C : ℝ} (hC : 0 ≤ C)
    (hF : ∀ n, Continuous (F n)) (hf : Continuous f)
    (he : ∀ x, Tendsto (fun n => F n x) atTop (𝓝 (f x)))
    (hb : ∀ᶠ n in atTop, MemLp (F n) p volume ∧ lpNorm (F n) p volume ≤ C) :
    MemLp f p volume ∧ lpNorm f p volume ≤ C := by
  have hlim := Lp.eLpNorm_lim_le_liminf_eLpNorm (μ := volume) (p := p)
    (fun n => (hF n).aestronglyMeasurable) f hf.aestronglyMeasurable (.of_forall he)
  have hbound : eLpNorm f p volume ≤ ENNReal.ofReal C := hlim.trans
    (liminf_le_of_frequently_le' (hb.mono fun n hn => by
      rw [← ofReal_lpNorm hn.1]
      exact ENNReal.ofReal_le_ofReal hn.2).frequently)
  have hm : MemLp f p volume := hbound.trans_lt ENNReal.ofReal_lt_top
  exact ⟨hm, by simpa only [toReal_eLpNorm, ENNReal.toReal_ofReal hC] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound⟩

private def step (n : ℕ) : ℝ := 1 / (↑n+1)

private theorem step_ne_zero (n : ℕ) : step n ≠ 0 := by unfold step; positivity

private theorem step_tendsto : Tendsto step atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

private theorem step_tendsto_punctured : Tendsto step atTop (𝓝[≠] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨step_tendsto, .of_forall step_ne_zero⟩

private def spaceQuotient (f : Function3) (i : Axis) (h : ℝ) : Function3 :=
  fun x => (f (x + h • axis i) - f x) / h

private theorem spatial_line_hasDerivAt {f : Function3} (hf : Differentiable ℝ f)
    (i : Axis) (x : Space3) (s : ℝ) :
    HasDerivAt (fun t : ℝ => f (x + t • axis i)) (partialD f i (x + s • axis i)) s := by
  have h := ((hf (x+s • axis i)).hasFDerivAt).comp_hasDerivAt s
    (((hasDerivAt_id' s).smul_const (axis i)).const_add x)
  simpa only [partialD, one_smul, Function.comp_def] using h

private theorem spaceQuotient_memLp {f : Function3} (hf : ContDiff ℝ 1 f)
    (i : Axis) {h C : ℝ} (hh : h ≠ 0) (hC : 0 ≤ C)
    (hb : MemLp (partialD f i) 2 volume ∧ lpNorm (partialD f i) 2 volume ≤ C) :
    MemLp (spaceQuotient f i h) 2 volume ∧ lpNorm (spaceQuotient f i h) 2 volume ≤ C := by
  let F (s : ℝ) (x : Space3) := f (x + s • axis i)
  let D (s : ℝ) (x : Space3) := partialD f i (x + s • axis i)
  have hd : Continuous (fun p : ℝ × Space3 => D p.1 p.2) :=
    (partialD_continuous hf i).comp (continuous_snd.add (continuous_fst.smul continuous_const))
  have he : timeQuotient F h 0 = spaceQuotient f i h := by
    funext x
    simp only [timeQuotient, F, spaceQuotient, zero_add, zero_smul, add_zero]
  rw [← he]
  apply timeQuotient_memLp_bound (I := univ) (D := D) hC hh
    (fun _ _ => mem_univ _) (fun s _ x => spatial_line_hasDerivAt (hf.differentiable one_ne_zero) i x s)
    hd.continuousOn
  intro s _
  have ht := measurePreserving_add_right (volume : Measure Space3) (s • axis i)
  have hmem := hb.1.comp_measurePreserving ht
  refine ⟨hmem, ?_⟩
  change lpNorm (partialD f i ∘ fun x => x + s • axis i) 2 volume ≤ C
  rw [← toReal_eLpNorm, eLpNorm_comp_measurePreserving hb.1.aestronglyMeasurable ht, toReal_eLpNorm]
  exact hb.2

private theorem spaceQuotient_tendsto {f : Function3} (hf : ContDiff ℝ 1 f)
    (i : Axis) (x : Space3) :
    Tendsto (fun n => spaceQuotient f i (step n) x) atTop (𝓝 (partialD f i x)) := by
  have hd := (spatial_line_hasDerivAt (hf.differentiable one_ne_zero) i x 0).tendsto_slope_zero
  simpa only [Function.comp_def, spaceQuotient, zero_add, zero_smul, add_zero, smul_eq_mul,
    div_eq_mul_inv, mul_comm] using hd.comp step_tendsto_punctured

/-- A time quotient inherits the spatial L² gradient bound of the
pointwise time derivative. Spatial difference quotients avoid assuming
that mixed differentiation has already been proved. -/
theorem timeQuotient_partialD_memLp_bound
    {F D : ℝ → Function3} {I : Set ℝ} {C t h : ℝ} (hC : 0 ≤ C) (hh : h ≠ 0)
    (hs : ∀ s ∈ Icc (0 : ℝ) 1, t + h*s ∈ I)
    (hF : ∀ s ∈ I, ContDiff ℝ 1 (F s)) (hD : ∀ s ∈ I, ContDiff ℝ 1 (D s))
    (hd : ∀ s ∈ I, ∀ x, HasDerivAt (F · x) (D s x) s)
    (hc : ContinuousOn (fun p : ℝ × Space3 => D p.1 p.2) (I ×ˢ (univ : Set Space3)))
    (i : Axis)
    (hb : ∀ s ∈ I, MemLp (partialD (D s) i) 2 volume ∧ lpNorm (partialD (D s) i) 2 volume ≤ C) :
    MemLp (partialD (timeQuotient F h t) i) 2 volume ∧
      lpNorm (partialD (timeQuotient F h t) i) 2 volume ≤ C := by
  have h₀ : t ∈ I := by simpa only [mul_zero, add_zero] using hs 0 (by simp)
  have h₁ : t+h ∈ I := by simpa only [mul_one] using hs 1 (by simp)
  have hQ : ContDiff ℝ 1 (timeQuotient F h t) := ((hF _ h₁).sub (hF _ h₀)).div_const h
  refine memLp_of_pointwise_limit_bound hC (F := fun n => spaceQuotient (timeQuotient F h t) i (step n))
    (fun n => ((hQ.continuous.comp (continuous_id.add continuous_const)).sub hQ.continuous).div_const _)
    (partialD_continuous hQ i) (spaceQuotient_tendsto hQ i) (.of_forall fun n => ?_)
  let F' (s : ℝ) := spaceQuotient (F s) i (step n)
  let D' (s : ℝ) := spaceQuotient (D s) i (step n)
  have hD' : ContinuousOn (fun p : ℝ × Space3 => D' p.1 p.2) (I ×ˢ (univ : Set Space3)) := by
    have hm : MapsTo (fun p : ℝ × Space3 => (p.1, p.2 + step n • axis i))
        (I ×ˢ (univ : Set Space3)) (I ×ˢ (univ : Set Space3)) := fun p hp => ⟨hp.1, mem_univ _⟩
    have h := hc.comp (continuous_fst.prodMk (continuous_snd.add continuous_const)).continuousOn hm
    exact (h.sub hc).div_const _
  have he : spaceQuotient (timeQuotient F h t) i (step n) = timeQuotient F' h t := by
    funext x
    simp only [timeQuotient, F', spaceQuotient, div_eq_mul_inv]
    ring
  rw [he]
  exact timeQuotient_memLp_bound hC hh hs
    (fun s ht x => ((hd s ht (x + step n • axis i)).sub (hd s ht x)).div_const _)
    hD' (fun s ht => spaceQuotient_memLp (hD s ht) i (step_ne_zero n) hC (hb s ht))

/-- Square-integrable spatial gradients of a smooth pointwise time
derivative give its Dirichlet L⁶ membership from that of the lower jet. -/
theorem timeDerivative_memLp_six {F D : ℝ → Function3} {I : Set ℝ}
    (hoI : IsOpen I) (hcI : Convex ℝ I) {C t : ℝ} (hC : 0 ≤ C) (ht : t ∈ I)
    (hF : ∀ s ∈ I, ContDiff ℝ 1 (F s)) (hD : ∀ s ∈ I, ContDiff ℝ 1 (D s))
    (hd : ∀ s ∈ I, ∀ x, HasDerivAt (F · x) (D s x) s)
    (hc : ContinuousOn (fun p : ℝ × Space3 => D p.1 p.2) (I ×ˢ (univ : Set Space3)))
    (h6 : ∀ s ∈ I, MemLp (F s) 6 volume)
    (hb : ∀ s ∈ I, ∀ i : Axis,
      MemLp (partialD (D s) i) 2 volume ∧ lpNorm (partialD (D s) i) 2 volume ≤ C) :
    MemLp (D t) 6 volume := by
  classical
  have hT : Tendsto (fun n => t + step n) atTop (𝓝 t) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := t)).add step_tendsto
  have hnear : ∀ᶠ n in atTop, t + step n ∈ I := hT.eventually (hoI.mem_nhds ht)
  let G (n : ℕ) : Function3 := if t+step n ∈ I then timeQuotient F (step n) t else 0
  have hG (n : ℕ) : ContDiff ℝ 1 (G n) := by
    dsimp only [G]
    split
    · exact ((hF _ ‹_›).sub (hF _ ht)).div_const _
    · exact contDiff_const
  have hlim (x : Space3) : Tendsto (fun n => G n x) atTop (𝓝 (D t x)) := by
    apply ((hd t ht x).tendsto_slope_zero.comp step_tendsto_punctured).congr'
    filter_upwards [hnear] with n hn
    simp only [G, ite_eq_left hn, Function.comp_def, timeQuotient, div_eq_mul_inv, smul_eq_mul, mul_comm]
  have hbound : ∀ᶠ n in atTop, MemLp (G n) 6 volume ∧
      lpNorm (G n) 6 volume ≤ compactSobolevConstant * ∑ _ : Axis, C := by
    filter_upwards [hnear] with n hn
    have hseg (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : t + step n*s ∈ I := by
      have h := hcI ht hn (sub_nonneg.mpr hs.2) hs.1 (sub_add_cancel 1 s)
      convert h using 1
      simp only [smul_eq_mul]
      ring
    have he : G n = timeQuotient F (step n) t := ite_eq_left hn
    have h2 (i : Axis) := timeQuotient_partialD_memLp_bound hC (step_ne_zero n) hseg
      hF hD hd hc i (fun s hs => hb s hs i)
    have hm : MemLp (G n) 6 volume := by
      rw [he]
      convert ((h6 _ hn).sub (h6 _ ht)).const_smul (step n)⁻¹ using 1
      ext x
      simp only [timeQuotient, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, div_eq_mul_inv, mul_comm]
    have hb' := sobolev_l6_of_memLp (hG n) (fun i => by rw [he]; exact (h2 i).1) (Or.inr hm)
    refine ⟨hb'.1, hb'.2.trans (mul_le_mul_of_nonneg_left ?_ compactSobolevConstant_nonneg)⟩
    exact Finset.sum_le_sum (fun i _ => by rw [he]; exact (h2 i).2)
  exact (memLp_of_pointwise_limit_bound
    (mul_nonneg compactSobolevConstant_nonneg (Finset.sum_nonneg fun _ _ => hC))
    (fun n => (hG n).continuous) (hD t ht).continuous hlim hbound).1


open QG.ScalarModel.BH QG.Approximation QG.Canonical QG.Canonical.BH.Calibration
open private onBranch_full_spatial_jet_bound from QG.Scalar.Geometry.MassVariation.MassRaySpatialJetRecovery

private theorem spatial_lipschitz_of_three_jets {I : Set ℝ} {F : ℝ → Function3} {C : ℝ}
    (hC : 0 ≤ C) (hF : ∀ t ∈ I, ContDiff ℝ 3 (F t))
    (hb : ∀ t ∈ I, ∀ l : List Axis, 0 < l.length → l.length ≤ 3 →
      MemLp (spatialDerivative (F t) l) 2 volume ∧
        lpNorm (spatialDerivative (F t) l) 2 volume ≤ C) :
    ∃ L : ℝ≥0, ∀ t ∈ I, LipschitzOnWith L (F t) univ := by
  obtain ⟨K, hK, hSob⟩ := norm_le_homogeneous_spatial_jets
  let M := K * ((∑ _ : Axis, C) + ∑ _ : Axis, ∑ _ : Axis, C)
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  let L : ℝ≥0 := ⟨∑ i : Axis, M * ‖(EuclideanSpace.proj i : Space3 →L[ℝ] ℝ)‖,
    Finset.sum_nonneg fun i _ => mul_nonneg hM (norm_nonneg _)⟩
  refine ⟨L, fun t ht => lipschitzOnWith_univ.mpr ?_⟩
  have h₁ (i : Axis) : MemLp (partialD (F t) i) 2 volume :=
    (hb t ht [i] (by simp) (by simp)).1
  have h₂ (i j : Axis) :
      MemLp (partialD (partialD (F t) i) j) 2 volume ∧
      lpNorm (partialD (partialD (F t) i) j) 2 volume ≤ C :=
    hb t ht [j, i] (by simp) (by simp)
  have h₃ (i j k : Axis) :
      MemLp (partialD (partialD (partialD (F t) i) j) k) 2 volume ∧
      lpNorm (partialD (partialD (partialD (F t) i) j) k) 2 volume ≤ C :=
    hb t ht [k, j, i] (by simp) (by simp)
  apply lipschitzWith_of_nnnorm_fderiv_le ((hF t ht).differentiable (by norm_num))
  intro x
  rw [← NNReal.coe_le_coe, coe_nnnorm, fderiv_partialD]
  apply (norm_sum_le _ _).trans
  change _ ≤ ∑ i : Axis, M * ‖(EuclideanSpace.proj i : Space3 →L[ℝ] ℝ)‖
  apply Finset.sum_le_sum
  intro i _
  rw [norm_smul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  have hs : ContDiff ℝ 2 (partialD (F t) i) := partialD_smooth (hF t ht) i
  have hm : MemLp (partialD (F t) i) 6 volume :=
    (sobolev_l6_of_memLp (hs.of_le (by norm_num)) (fun j => (h₂ i j).1) (Or.inl (h₁ i))).1
  exact (hSob _ hs hm (fun j => (h₂ i j).1) (fun j k => (h₃ i j k).1) x).trans
    (mul_le_mul_of_nonneg_left
      (add_le_add (Finset.sum_le_sum fun j _ => (h₂ i j).2)
        (Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => (h₃ i j k).2)) hK.le)

/-- If the first five pointwise time jets of a selected normalized ray
are spatially smooth, the chart supplies their Dirichlet integrability
and the ray is jointly C⁴. -/
theorem onBranch_joint_auxiliary_ray_of_spatial_jet_smooth
    {y v : Amp} {a : Aux} {d : ℝ} {B : ℕ → ℝ} {solve : Amp → Aux}
    (hbranch : Canonical.BH.onBranch y a 6 d B solve)
    (hy : SmoothEnergy y) (hv : SmoothEnergy v) (hn : xNorm 6 v ≤ 1)
    {I : Set ℝ} (hoI : IsOpen I) (hcI : Convex ℝ I)
    (hnear : ∀ t ∈ I, xNorm 6 (y + t • v - y) < d) (q : AuxiliarySlot)
    (hreg : ∀ k, 1 ≤ k → k ≤ 5 → ∀ t ∈ I, ∀ m : ℕ,
      ContDiff ℝ m (auxiliarySlot (parameterJetAux (fun s => solve (y + s • v)) k t) q)) :
    ContDiffOn ℝ 4 (fun p : ℝ × Space3 => auxiliarySlot (solve (y + p.1 • v)) q p.2)
      (I ×ˢ (univ : Set Space3)) := by
  let f (t : ℝ) (x : Space3) := auxiliarySlot (solve (y + t • v)) q x
  let Z (k : ℕ) (t : ℝ) := auxiliarySlot (parameterJetAux (fun s => solve (y + s • v)) k t) q
  have he (k : ℕ) (t : ℝ) (x : Space3) : Z k t x = iteratedDeriv k (f · x) t :=
    parameterJetAux_apply _ k t q x
  have hzero (t : ℝ) : Z 0 t = f t := funext fun x => (he 0 t x).trans (by simp only [iteratedDeriv_zero])
  have hstat (t : ℝ) (ht : t ∈ I) : Energy.Stationary units (y + t • v) 0 (solve (y + t • v)) :=
    (hbranch.2 _ (fun m => x_add (hy m) (x_smul t (hv m))) (hnear t ht)).1
  have hsp (k : ℕ) (hk : k ≤ 5) (t : ℝ) (ht : t ∈ I) (m : ℕ) :
      ContDiff ℝ m (Z k t) := by
    by_cases h : k = 0
    · rw [h, hzero]
      exact (hstat t ht).regular _ (auxiliarySlot_mem _ q) |>.1 m
    · exact hreg k (by omega) hk t ht m
  have hder (k : ℕ) (t : ℝ) (ht : t ∈ I) (x : Space3) :
      HasDerivAt (fun s => Z k s x) (Z (k+1) t x) t := by
    have hd := onBranch_aux_value_contDiffAt hbranch hy hv (hnear t ht) q x (k+1)
    have hv' := hd.differentiableAt_iteratedFDeriv (m := k)
      (show (k : ℕ∞ω) < ((k+1 : ℕ) : ℕ∞ω) by exact_mod_cast Nat.lt_succ_self k)
    let E := ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => ℝ) ℝ (fun _ => 1)
    have hdiff : DifferentiableAt ℝ (iteratedDeriv k (f · x)) t := E.differentiableAt.comp t hv'
    simpa only [he, iteratedDeriv_succ] using hdiff.hasDerivAt
  have h2 (k : ℕ) (t : ℝ) (ht : t ∈ I) (l : List Axis)
      (h₀ : 0 < l.length) (hl : l.length ≤ 7) :
      MemLp (spatialDerivative (Z k t) l) 2 volume ∧
        lpNorm (spatialDerivative (Z k t) l) 2 volume ≤ max (B k) 0 :=
    onBranch_full_spatial_jet_bound hbranch hy hv hn (hnear t ht) k q h₀ hl
  have hjoint (k : ℕ) (hk : k ≤ 5) :
      ContinuousOn (fun p : ℝ × Space3 => Z k p.1 p.2) (I ×ˢ (univ : Set Space3)) := by
    obtain ⟨L, hL⟩ := spatial_lipschitz_of_three_jets (le_max_right (B k) 0)
      (fun t ht => hsp k hk t ht 3) (fun t ht l hl hl' => h2 k t ht l hl (by omega))
    apply continuousOn_prod_of_continuousOn_lipschitzOnWith' _ L hL
    exact fun x _ t ht => (hder k t ht x).continuousAt.continuousWithinAt
  have h6 (k : ℕ) (hk : k ≤ 5) (t : ℝ) (ht : t ∈ I) : MemLp (Z k t) 6 volume := by
    induction k generalizing t with
    | zero =>
      rw [hzero]
      exact (hstat t ht).dirichlet _ (auxiliarySlot_mem _ q)
    | succ k ih =>
      exact timeDerivative_memLp_six hoI hcI (le_max_right (B (k+1)) 0) ht
        (fun s hs => hsp k (by omega) s hs 1) (fun s hs => hsp (k+1) hk s hs 1)
        (hder k) (hjoint (k+1) hk) (ih (by omega))
        (fun s hs i => h2 (k+1) s hs [i] (by simp) (by simp))
  exact onBranch_joint_auxiliary_ray_of_spatial_jet_regularity hbranch hy hv hn hoI hcI hnear q
    (fun k _ hk t ht => ⟨hsp k hk t ht, h6 k hk t ht⟩)


/-- On each normalized selected ray, spatial smoothness of the first five time jets
supplies the true action Hessian
in the original covariance direction. -/
theorem continuation_finite_covariance_hessians_of_spatial_jet_smooth
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) {K : Set ℝ} (hK : IsCompact K)
    {p : Composite.Prior} (D : ∀ a n, Difference p n (A.tangent a p.date))
    (hreg : ∀ a ∈ K, ∀ n, ∀ i : Fin (D a n).size,
      let v := normalizedCovariance ((D a n).dir i)
      ∃ ρ > (0 : ℝ), ∀ k, 1 ≤ k → k ≤ 5 → ∀ t ∈ Metric.ball 0 ρ,
        ∀ q : AuxiliarySlot,
          let Z := auxiliarySlot (parameterJetAux (fun s => A.solve a (packet (A.y a) v s)) k t) q
          ∀ m : ℕ, ContDiff ℝ m Z) :
    ∃ d > (0 : ℝ), ∃ B : ℕ → ℝ, ∀ a ∈ K,
      Canonical.BH.onBranch (A.y a) (A.a a) 6 d B (A.solve a) ∧
      ∀ n, ∀ i : Fin (D a n).size,
        let v := (D a n).dir i
        let F := fun t => Energy.action units (packet (A.y a) v t) 0
          (A.solve a (packet (A.y a) v t))
        ContDiffAt ℝ 2 F 0 ∧
        iteratedDeriv 2 F 0 = ∫ x, deriv (deriv (massRayDensity (A.y a) (A.solve a) v · x)) 0 := by
  obtain ⟨I, _, _, hKI, _, _, _, d, hd, _, _, _, ⟨B, hB⟩, _⟩ := A.moves K hK
  apply continuation_finite_covariance_hessians_of_joint_lift A hK D
  intro a ha n i
  let v := normalizedCovariance ((D a n).dir i)
  let w := toEnergy units v
  have hv : SmoothEnergy (toEnergy units ((D a n).dir i)) := ((D a n).regular i).2
  have hw : SmoothEnergy w := normalizedCovariance_smooth hv
  have hn : xNorm 6 w ≤ 1 := normalizedCovariance_xNorm hv
  have hy : SmoothEnergy (A.y a) := (A.lift a).2.1
  obtain ⟨ρ, hρ, hJ⟩ := hreg a ha n i
  let r := min d ρ
  have hr : 0 < r := lt_min hd hρ
  have hsub : Metric.ball (0 : ℝ) r ⊆ Metric.ball 0 ρ := Metric.ball_subset_ball (min_le_right _ _)
  have hnear (t : ℝ) (ht : t ∈ Metric.ball (0 : ℝ) r) : xNorm 6 (A.y a + t • w - A.y a) < d := by
    rw [add_comm (A.y a), add_sub_cancel_right, xNorm_smul t (hw 6)]
    have ht' : |t| < r := by simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using ht
    calc
      |t| * xNorm 6 w ≤ |t| * 1 := mul_le_mul_of_nonneg_left hn (abs_nonneg t)
      _ = |t| := mul_one _
      _ < r := ht'
      _ ≤ d := min_le_left _ _
  refine ⟨r, hr, fun q => ?_⟩
  exact onBranch_joint_auxiliary_ray_of_spatial_jet_smooth (hB a (hKI ha)) hy hw hn
    Metric.isOpen_ball (convex_ball _ _) hnear q (fun k h₁ h₅ t ht => hJ k h₁ h₅ t (hsub ht) q)


end QG.Scalar.Geometry.Dirichlet
