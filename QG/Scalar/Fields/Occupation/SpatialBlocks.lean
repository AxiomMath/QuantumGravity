import QG.Scalar.Fields.Occupation.SpatialPair
import QG.Scalar.Fields.Occupation.SpatialCells
import QG.Scalar.Fields.Occupation.DistanceAssembly
import QG.Scalar.Fields.Occupation.LocalizerSum

/-! The positive spatial pair form on each particle cutoff. -/

noncomputable section
open Filter MeasureTheory
open scoped Classical InnerProductSpace ComplexOrder
namespace QG.Scalar.Fields
open ScalarModel BH Boson Recognition

/-- The sum of a measurable function of the rounded energy over all legs. -/
def spatialStatisticObservable {A : Type} [MeasurableSpace A] [AddCommMonoid A] [MeasurableAdd₂ A]
    (c : Constants) (f : ℝ → A) (hf : Measurable f) : ShellObservable A where
  value _ k := ∑ i, f (Guard.leg c (k i))
  measurable _ := by
    have hleg : Measurable (Guard.leg c) :=
      measurable_rounded.comp (continuous_const.mul continuous_norm).measurable
    exact Finset.univ.measurable_sum fun i _ => hf.comp (hleg.comp (measurable_pi_apply i))
  perm _ σ k := Equiv.sum_comp σ fun i => f (Guard.leg c (k i))

private theorem measurable_ratioContribution : Measurable (fun a : ℝ => a ^ 2 / (1 + a)) :=
  (measurable_id.pow_const 2).div (measurable_const.add measurable_id)

private theorem roundedRatioObservable_statistic (c : Constants) :
    roundedRatioObservable c =
      spatialStatisticObservable c (fun a => (a, a ^ 2 / (1 + a)))
        (measurable_id.prodMk measurable_ratioContribution) := by
  unfold roundedRatioObservable spatialStatisticObservable
  congr
  funext n k
  exact prod_mk_sum Finset.univ (fun i => Guard.leg c (k i))
    (fun i => Guard.leg c (k i) ^ 2 / (1 + Guard.leg c (k i)))

variable {A : Type} [MeasurableSpace A] [AddCommMonoid A] [MeasurableAdd₂ A]

variable {H : Hilbert} (S : Sectors H) (c : Constants) (j : ℕ)
  {n : ℕ} (i t : Fin n) (hit : i ≠ t) (p : ℕ × ℕ) (l : Spins n)

private def spatialRead : H.E →L[ℂ] GuardShellL2 n :=
  (guardRestrictedTwoLegsOp c j i t hit p.1 p.2).comp (spinCoord S n l)

private theorem spatialRead_ae (v : H.E) :
    ⇑(spatialRead S c j i t hit p l v) =ᵐ[volume]
      (guardPairPositionRegion c j i t).indicator
        (fun k => Guard.twoLegs c i t p.1 p.2 (S.wave n v) k l) := by
  have he : spinCoord S n l v =
      ((S.valid n v).1 l).toLp (fun k => S.wave n v k l) :=
    sqRepEq ((S.valid n v).1 l)
  simpa only [spatialRead, ContinuousLinearMap.comp_apply, he] using
    guardRestrictedTwoLegsOp_apply_toLp_ae c j i t hit p.1 p.2 _ l ((S.valid n v).1 l)

private theorem spatialRead_norm (v : H.E) :
    ‖spatialRead S c j i t hit p l v‖ ^ 2 =
      ∫ k in guardPairPositionRegion c j i t, ‖Guard.twoLegs c i t p.1 p.2 (S.wave n v) k l‖ ^ 2 := by
  simpa only [spatialRead, ContinuousLinearMap.comp_apply,
    show spinCoord S n l v = ((S.valid n v).1 l).toLp (fun k => S.wave n v k l) from
      sqRepEq ((S.valid n v).1 l)] using
    guardRestrictedTwoLegsOp_norm_sq c j i t hit p.1 p.2 _ l ((S.valid n v).1 l)

private theorem spinCoord_particleCut (N : ℕ) (v : H.E) :
    spinCoord S n l (particleCut S N v) = if n ≤ N then spinCoord S n l v else 0 := by
  apply Lp.ext
  filter_upwards [spinCoord_ae S (particleCut S N v) l, spinCoord_ae S v l,
    particleCut_wave S N n v] with k h₁ h₂ h₃
  by_cases hn : n ≤ N
  · simp [hn, h₁, h₂, h₃]
  · simp [hn, h₁, h₃]

private theorem spatialRead_particleCut (N : ℕ) :
    (spatialRead S c j i t hit p l).comp (particleCut S N) =
      if n ≤ N then spatialRead S c j i t hit p l else 0 := by
  ext v
  simp only [ContinuousLinearMap.comp_apply]
  unfold spatialRead
  rw [ContinuousLinearMap.comp_apply, spinCoord_particleCut]
  split <;> simp [*]

private theorem spatialRead_inner_mask (v u : H.E) {f : ℝ → A} (hf : Measurable f)
    {B : Set A} (hB : MeasurableSet B) :
    let P := ((spatialStatisticObservable c f hf).spectral S).P B
    let K := spatialRead S c j i t hit p l
    ⟪K (P v), K u⟫_ℂ = ⟪K v, K (P u)⟫_ℂ := by
  let P := ((spatialStatisticObservable c f hf).spectral S).P B
  let K := spatialRead S c j i t hit p l
  let g (v : H.E) : Sector n := fun k =>
    if (∑ q, f (Guard.leg c (k q))) ∈ B then S.wave n v k else 0
  have hmask (v : H.E) : S.wave n (P v) =ᵐ[volume] g v :=
    (spatialStatisticObservable c f hf).spectral_event S B hB n v
  have hout (v : H.E) : ⇑(K (P v)) =ᵐ[volume]
      fun k => if spatialOutputStatistic c f i t p.1 p.2 k ∈ B then K v k else 0 := by
    have hv (z : H.E) : spinCoord S n l z =
        ((S.valid n z).1 l).toLp (fun k => S.wave n z k l) := sqRepEq ((S.valid n z).1 l)
    have hgl : MemLp (fun k => g v k l) 2 volume :=
      ((S.valid n (P v)).1 l).ae_eq ((hmask v).mono fun _ hk => congrFun hk l)
    have he : spinCoord S n l (P v) = hgl.toLp (fun k => g v k l) := by
      rw [hv]
      exact MemLp.toLp_congr _ _ ((hmask v).mono fun _ hk => congrFun hk l)
    have hK : ⇑(K (P v)) =ᵐ[volume] (guardPairPositionRegion c j i t).indicator
        (fun k => Guard.twoLegs c i t p.1 p.2 (g v) k l) := by
      change ⇑(guardRestrictedTwoLegsOp c j i t hit p.1 p.2 (spinCoord S n l (P v))) =ᵐ[volume] _
      rw [he]
      exact guardRestrictedTwoLegsOp_apply_toLp_ae c j i t hit p.1 p.2 (g v) l hgl
    filter_upwards [hK, spatialRead_ae S c j i t hit p l v] with k hk hvk
    rw [hk, hvk]
    by_cases hpos : k ∈ guardPairPositionRegion c j i t
    · simp only [Set.indicator_of_mem hpos]
      exact twoLegs_statisticEvent c f i t hit p.1 p.2 B _ k l
    · simp [hpos]
  change ⟪K (P v), K u⟫_ℂ = ⟪K v, K (P u)⟫_ℂ
  rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hout v, hout u] with k hv hu
  change ⟪K (P v) k, K u k⟫_ℂ = ⟪K v k, K (P u) k⟫_ℂ
  by_cases hk : spatialOutputStatistic c f i t p.1 p.2 k ∈ B <;> simp [hv, hu, hk]

private def spatialWeight : ℝ := Guard.cellEnergy p.1 * Guard.cellEnergy p.2 / (r j)^2

private def spatialTerm : Op H :=
  spatialWeight j p • (spatialRead S c j i t hit p l).adjoint.comp (spatialRead S c j i t hit p l)

private theorem spatialTerm_positive : (spatialTerm S c j i t hit p l).IsPositive :=
  (ContinuousLinearMap.isPositive_adjoint_comp_self _).smul_of_nonneg (by
    change (0 : ℂ) ≤ (spatialWeight j p : ℂ)
    rw [Complex.zero_le_real]
    unfold spatialWeight Guard.cellEnergy
    apply div_nonneg _ (sq_nonneg _)
    apply mul_nonneg <;> exact pow_nonneg (div_nonneg (by norm_num) (by positivity)) _)

private theorem spatialTerm_particleCut (N : ℕ) :
    spatialTerm S c j i t hit p l * particleCut S N =
      if n ≤ N then spatialTerm S c j i t hit p l else 0 := by
  unfold spatialTerm
  rw [smul_mul_assoc]
  change spatialWeight j p • ((spatialRead S c j i t hit p l).adjoint.comp
    ((spatialRead S c j i t hit p l).comp (particleCut S N))) = _
  rw [spatialRead_particleCut]
  split <;> simp

private theorem spatialTerm_commute {f : ℝ → A} (hf : Measurable f)
    {B : Set A} (hB : MeasurableSet B) :
    Commute (spatialTerm S c j i t hit p l) (((spatialStatisticObservable c f hf).spectral S).P B) := by
  let P := ((spatialStatisticObservable c f hf).spectral S).P B
  let K := spatialRead S c j i t hit p l
  have hP : IsSelfAdjoint P := ((spatialStatisticObservable c f hf).spectral S).symm _ hB
  have h : Commute (K.adjoint.comp K) P := by
    apply ContinuousLinearMap.ext
    intro u
    apply ext_inner_left ℂ
    intro v
    change ⟪v,K.adjoint (K (P u))⟫_ℂ = ⟪v,P (K.adjoint (K u))⟫_ℂ
    rw [ContinuousLinearMap.adjoint_inner_right]
    conv_rhs =>
      rw [← hP.adjoint_eq, ContinuousLinearMap.adjoint_inner_right,
        ContinuousLinearMap.adjoint_inner_right]
    exact (spatialRead_inner_mask S c j i t hit p l v u hf hB).symm
  exact h.smul_left _

private theorem spatialTerm_diag (v : H.E) :
    (⟪v,spatialTerm S c j i t hit p l v⟫_ℂ).re =
      spatialWeight j p * ∫ k in guardPairPositionRegion c j i t,
        ‖Guard.twoLegs c i t p.1 p.2 (S.wave n v) k l‖ ^ 2 := by
  change (⟪v, spatialWeight j p • (spatialRead S c j i t hit p l).adjoint
    (spatialRead S c j i t hit p l v)⟫_ℂ).re = _
  rw [inner_smul_right_eq_smul, ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K,
    RCLike.ofReal_eq_complex_ofReal, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, ← Complex.ofReal_pow, Complex.ofReal_re, spatialRead_norm]

private def activePairs (j : ℕ) : Finset (ℕ × ℕ) := (finite_spatialCellPairs j).toFinset

private theorem mem_activePairs {j : ℕ} {p : ℕ × ℕ} :
    p ∈ activePairs j ↔ Guard.cellEnergy p.1 ∈ Guard.spatialBand j ∧
      Guard.cellEnergy p.2 ∈ Guard.spatialBand j :=
  Set.Finite.mem_toFinset (finite_spatialCellPairs j)

variable (n) in
private def spatialShell : Op H :=
  ∑ i : Fin n, ∑ t : Fin n, if hit : i ≠ t then
    ∑ p ∈ activePairs j, ∑ l : Spins n, spatialTerm S c j i t hit p l
  else 0

private theorem spatialShell_positive (n : ℕ) : (spatialShell S c j n).IsPositive := by
  unfold spatialShell
  refine ContinuousLinearMap.isPositive_sum _ fun i _ =>
    ContinuousLinearMap.isPositive_sum _ fun t _ => ?_
  split
  · exact ContinuousLinearMap.isPositive_sum _ fun p _ =>
      ContinuousLinearMap.isPositive_sum _ fun l _ => spatialTerm_positive S c j i t _ p l
  · exact ContinuousLinearMap.isPositive_zero

private theorem spatialShell_particleCut (N n : ℕ) :
    spatialShell S c j n * particleCut S N = if n ≤ N then spatialShell S c j n else 0 := by
  rw [spatialShell]
  simp_rw [Finset.sum_mul]
  by_cases hn : n ≤ N
  · rw [ite_eq_left hn]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun t _ => ?_
    split <;> simp [Finset.sum_mul, spatialTerm_particleCut, hn]
  · rw [ite_eq_right hn]
    apply Finset.sum_eq_zero
    intro i _
    apply Finset.sum_eq_zero
    intro t _
    split <;> simp [Finset.sum_mul, spatialTerm_particleCut, hn]

private theorem spatialShell_commute (n : ℕ) {f : ℝ → A} (hf : Measurable f)
    {B : Set A} (hB : MeasurableSet B) :
    Commute (spatialShell S c j n) (((spatialStatisticObservable c f hf).spectral S).P B) := by
  unfold spatialShell
  refine Commute.sum_left _ _ _ fun i _ =>
    Commute.sum_left _ _ _ fun t _ => ?_
  split
  · exact Commute.sum_left _ _ _ fun p _ => Commute.sum_left _ _ _ fun l _ =>
      spatialTerm_commute S c j i t _ p l hf hB
  · exact Commute.zero_left _

private theorem spatialShell_diag (v : H.E) (n : ℕ) :
    (⟪v,spatialShell S c j n v⟫_ℂ).re =
      ∑ i : Fin n, ∑ t : Fin n, if i ≠ t then
        ∑' p, Guard.cellPair c j i t (S.wave n v) p else 0 := by
  unfold spatialShell
  simp only [sum_apply, inner_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun t _ => ?_
  by_cases hit : i ≠ t
  · simp only [dite_eq_left hit, ite_eq_left hit, sum_apply, inner_sum, Complex.re_sum,
      spatialTerm_diag]
    rw [tsum_eq_sum (s := activePairs j)]
    · refine Finset.sum_congr rfl fun p hp => ?_
      rw [Guard.cellPair, ite_eq_left (mem_activePairs.mp hp), ← Finset.mul_sum, spatialWeight]
      congr 1
      exact (integral_finsetSum _ fun l _ =>
        ((memLp_two_iff_integrable_sq_norm
          (guardTwoLegs_memLp_mass c i t hit p.1 p.2 _ l ((S.valid n v).1 l)).1.aestronglyMeasurable).mp
          (guardTwoLegs_memLp_mass c i t hit p.1 p.2 _ l ((S.valid n v).1 l)).1).restrict).symm
    · intro p hp
      exact ite_eq_right (fun h => hp (mem_activePairs.mpr h))
  · simp [hit]

/-- Both ordered tags and all spins are included in each finite particle block. -/
def spatialPairBlock (N : ℕ) : Op H :=
  ∑ n ∈ Finset.range (N + 1), spatialShell S c j n

theorem spatialPairBlock_positive (N : ℕ) : (spatialPairBlock S c j N).IsPositive :=
  ContinuousLinearMap.isPositive_sum _ fun n _ => spatialShell_positive S c j n

theorem spatialPairBlock_consistent (N M : ℕ) (hNM : N ≤ M) :
    spatialPairBlock S c j M * particleCut S N = spatialPairBlock S c j N := by
  simp only [spatialPairBlock, Finset.sum_mul, spatialShell_particleCut]
  rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hNM))]
  · exact Finset.sum_congr rfl fun n hn => ite_eq_left (Nat.le_of_lt_succ (Finset.mem_range.mp hn))
  · intro n _ hn
    exact ite_eq_right (fun h => hn (Finset.mem_range.mpr (Nat.lt_succ_of_le h)))

theorem spatialPairBlock_commute_statistic (N : ℕ) {f : ℝ → A} (hf : Measurable f)
    {B : Set A} (hB : MeasurableSet B) :
    Commute (spatialPairBlock S c j N) (((spatialStatisticObservable c f hf).spectral S).P B) :=
  Commute.sum_left _ _ _ fun n _ => spatialShell_commute S c j n hf hB

theorem spatialPairBlock_commute (N : ℕ) {B : Set ℝ} (hB : MeasurableSet B) :
    Commute (spatialPairBlock S c j N) (((roundedObservable c).spectral S).P B) :=
  spatialPairBlock_commute_statistic S c j N measurable_id hB

theorem spatialPairBlock_commute_ratio (N : ℕ) {B : Set ℝ} (hB : MeasurableSet B) :
    Commute (spatialPairBlock S c j N) (((ratioObservable c).spectral S).P B) :=
  spatialPairBlock_commute_statistic S c j N measurable_ratioContribution hB

theorem spatialPairBlock_commute_roundedRatio (N : ℕ) {B : Set (ℝ × ℝ)} (hB : MeasurableSet B) :
    Commute (spatialPairBlock S c j N) (((roundedRatioObservable c).spectral S).P B) := by
  rw [roundedRatioObservable_statistic]
  exact spatialPairBlock_commute_statistic S c j N
    (measurable_id.prodMk measurable_ratioContribution) hB

theorem spatialPairBlock_hasSum (N : ℕ) (v : H.E) (hv : particleCut S N v = v) :
    HasSum (fun n => ∑ i, ∑ t, if i ≠ t then
      ∑' p, Guard.cellPair c j i t (S.wave n v) p else 0) (⟪v, spatialPairBlock S c j N v⟫_ℂ).re := by
  simp only [spatialPairBlock, sum_apply, inner_sum, Complex.re_sum, spatialShell_diag]
  refine hasSum_sum_of_ne_finset_zero fun n hn => ?_
  have he := spatialShell_particleCut S c j N n
  rw [ite_eq_right (fun h => hn (Finset.mem_range.mpr (Nat.lt_succ_of_le h)))] at he
  have hz := DFunLike.congr_fun he v
  change spatialShell S c j n (particleCut S N v) = 0 at hz
  rw [hv] at hz
  rw [← spatialShell_diag S c j v n, hz, inner_zero_right, Complex.zero_re]

variable {c : Constants} {x : Realized c} {s : Schedule} {J : ℝ}

/-- The exact spatial distance spectrum preserves every additive shell statistic. -/
theorem spatialDistance_exists_with_statistics (b : Guard.Cut x s J) (S : Sectors x.H)
    (hF : x.F = S.fock c.hbar) (ha : b.a = (roundedObservable c).spectral S) (j : ℕ) :
    ∃ L : Spectrum x.H, Guard.distance b j L ∧
      ∀ {A : Type} [MeasurableSpace A] [AddCommMonoid A] [MeasurableAdd₂ A]
        {f : ℝ → A} (hf : Measurable f) {B : Set A}, MeasurableSet B →
          ∀ {D : Set ℝ}, MeasurableSet D →
            Commute (((spatialStatisticObservable c f hf).spectral S).P B) (L.P D) := by
  have hTC (N : ℕ) (B : Set ℝ) (hB : MeasurableSet B) :
      Commute (spatialPairBlock S c j N) (b.a.P B) := by
    rw [ha]
    exact spatialPairBlock_commute S c j N hB
  obtain ⟨L, hL, hc⟩ := distance_exists_with_commutation b j S hF ha (spatialPairBlock S c j)
    (spatialPairBlock_positive S c j) (spatialPairBlock_consistent S c j) hTC
    (spatialPairBlock_hasSum S c j)
  refine ⟨L, hL, ?_⟩
  intro A _ _ _ f hf B hB D hD
  rw [← boundedInd L hD]
  exact hc _ hB (fun N => spatialPairBlock_commute_statistic S c j N hf hB) (indBB hD)

/-- The exact spatial distance spectrum commutes with rounded-energy and ratio events. -/
theorem spatialDistance_exists (b : Guard.Cut x s J) (S : Sectors x.H)
    (hF : x.F = S.fock c.hbar) (ha : b.a = (roundedObservable c).spectral S) (j : ℕ) :
    ∃ L : Spectrum x.H, Guard.distance b j L ∧
      ∀ B, MeasurableSet B → ∀ D, MeasurableSet D →
        Commute (((ratioObservable c).spectral S).P B) (L.P D) := by
  obtain ⟨L, hL, hstat⟩ := spatialDistance_exists_with_statistics b S hF ha j
  exact ⟨L, hL, fun _ hB _ hD => hstat measurable_ratioContribution hB hD⟩

/-- The exact spatial distance spectrum commutes with joint rounded-energy and ratio events. -/
theorem spatialDistance_exists_with_roundedRatio (b : Guard.Cut x s J) (S : Sectors x.H)
    (hF : x.F = S.fock c.hbar) (ha : b.a = (roundedObservable c).spectral S) (j : ℕ) :
    ∃ L : Spectrum x.H, Guard.distance b j L ∧
      ∀ B, MeasurableSet B → ∀ D, MeasurableSet D →
        Commute (((roundedRatioObservable c).spectral S).P B) (L.P D) := by
  obtain ⟨L, hL, hstat⟩ := spatialDistance_exists_with_statistics b S hF ha j
  refine ⟨L, hL, fun B hB D hD => ?_⟩
  rw [roundedRatioObservable_statistic]
  exact hstat (measurable_id.prodMk measurable_ratioContribution) hB hD

/-- The spatial localizer preserves every additive shell statistic. -/
theorem spatialLocalizer_exists_with_statistics (b : Guard.Cut x s J) (S : Sectors x.H)
    (hF : x.F = S.fock c.hbar) (ha : b.a = (roundedObservable c).spectral S) :
    ∃ G, Guard.localizer b G ∧
      ∀ {A : Type} [MeasurableSpace A] [AddCommMonoid A] [MeasurableAdd₂ A]
        {f : ℝ → A} (hf : Measurable f) {B : Set A}, MeasurableSet B →
          Commute (((spatialStatisticObservable c f hf).spectral S).P B) G := by
  choose L hL hstat using spatialDistance_exists_with_statistics b S hF ha
  obtain ⟨G, hG, hseries⟩ := exists_guardLocalizer_with_series b L (fun j _ => hL j)
  refine ⟨G, hG, ?_⟩
  intro A _ _ _ f hf B hB
  refine guardLocalizerSeries_commute guardSteps.support.2.2.1 hseries _
    (fun D hD => ?_) (fun j _ D hD => hstat j hf hB hD)
  rw [ha]
  exact shell_commute S (spatialStatisticObservable c f hf) (roundedObservable c) hB hD

/-- The exact spatial localizer commutes with ratio events. -/
theorem spatialLocalizer_exists_with_ratio (b : Guard.Cut x s J) (S : Sectors x.H)
    (hF : x.F = S.fock c.hbar) (ha : b.a = (roundedObservable c).spectral S) :
    ∃ G, Guard.localizer b G ∧
      ∀ B, MeasurableSet B → Commute (((ratioObservable c).spectral S).P B) G := by
  obtain ⟨G, hG, hstat⟩ := spatialLocalizer_exists_with_statistics b S hF ha
  exact ⟨G, hG, fun _ hB => hstat measurable_ratioContribution hB⟩

/-- The exact spatial localizer commutes with joint rounded-energy and ratio events. -/
theorem spatialLocalizer_exists_with_roundedRatio (b : Guard.Cut x s J) (S : Sectors x.H)
    (hF : x.F = S.fock c.hbar) (ha : b.a = (roundedObservable c).spectral S) :
    ∃ G, Guard.localizer b G ∧
      ∀ B, MeasurableSet B → Commute (((roundedRatioObservable c).spectral S).P B) G := by
  obtain ⟨G, hG, hstat⟩ := spatialLocalizer_exists_with_statistics b S hF ha
  refine ⟨G, hG, fun B hB => ?_⟩
  rw [roundedRatioObservable_statistic]
  exact hstat (measurable_id.prodMk measurable_ratioContribution) hB

/-- The spatial localizer uses the exact two-leg Fourier distance and the
same rounded-energy spectrum as the sharp guard. -/
theorem spatialLocalizer_exists (b : Guard.Cut x s J) (S : Sectors x.H)
    (hF : x.F = S.fock c.hbar) (ha : b.a = (roundedObservable c).spectral S) :
    ∃ G, Guard.localizer b G := by
  obtain ⟨G, hG, _⟩ := spatialLocalizer_exists_with_statistics b S hF ha
  exact ⟨G, hG⟩

end QG.Scalar.Fields
