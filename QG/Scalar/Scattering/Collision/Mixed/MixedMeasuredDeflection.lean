import QG.Scalar.Scattering.Collision.Angular.MixedAngularLimit
import QG.Scalar.Scattering.Collision.Mixed.MixedMeasuredAuxiliary
import QG.Scalar.Scattering.Collision.Angular.ChargeSeed

/-! Narrowing the physical auxiliary mixed-channel packet. -/

noncomputable section

open Filter MeasureTheory Set NormedSpace
open scoped Classical ComplexConjugate ENNReal InnerProductSpace Topology

namespace QG.Scalar.Scattering
open ScalarModel

variable {c : Constants} {x : Realized c}

private def narrowBand (m δ : ℝ) : Set Four :=
  Metric.closedBall (m, (0 : Space3)) δ

private def narrowSection (m δ : ℝ) (u : Angular) : Four → Angular :=
  fun P a j => (restWeight m δ P : ℂ) * mixedChartSpin u P a j

private theorem narrowBand_bounds {m δ : ℝ} (hm : 0 < m) (hδm : δ < m / 4)
    {P : Four} (hP : P ∈ narrowBand m δ) :
    P ∈ futureCone ∧ P.1 ≤ m + δ ∧ m ^ 2 / 4 ≤ invariantMass P ^ 2 := by
  have h : ‖P - (m, (0 : Space3))‖ ≤ δ := Metric.mem_closedBall.mp hP
  have htime : |P.1 - m| ≤ δ := (norm_fst_le (P - (m, (0 : Space3)))).trans h
  have hspace : ‖P.2‖ ≤ δ := by
    simpa only [Prod.snd_sub, sub_zero] using (norm_snd_le (P - (m, (0 : Space3)))).trans h
  obtain ⟨hl, hu⟩ := abs_le.mp htime
  have hfuture : ‖P.2‖ < P.1 := by linarith
  have hE : m * (3/4) ≤ P.1 := by linarith
  have hmom : ‖P.2‖ ≤ m / 4 := hspace.trans hδm.le
  refine ⟨hfuture, by linarith, ?_⟩
  rw [invariantMass_sq_of_future P hfuture]
  have h₁ := pow_le_pow_left₀ (show 0 ≤ m * (3/4) by positivity) hE 2
  have h₂ := pow_le_pow_left₀ (norm_nonneg _) hmom 2
  nlinarith only [h₁, h₂, sq_nonneg m]

private theorem narrowBand_zero {m δ : ℝ} {P : Four} (hP : P ∉ narrowBand m δ) :
    restWeight m δ P = 0 := by
  have h : ¬ ‖P - (m, (0 : Space3))‖ < δ :=
    fun h => hP (Metric.mem_closedBall.mpr h.le)
  simp [restWeight, h]

private theorem measurable_narrowSection {m δ : ℝ} (hm : 0 < m) (hδm : δ < m / 4)
    {u : Angular} (hu : Continuous u) (i : Hel) :
    Measurable (fun z : Four × Angle => narrowSection m δ u z.1 z.2 i) := by
  let S : Set (Four × Angle) := Prod.fst ⁻¹' Metric.ball (m, (0 : Space3)) δ
  let F (z : Four × Angle) := (((2*Real.pi)^2 /
    Real.sqrt (volume.real (Metric.ball (0 : Four) δ)) : ℝ) : ℂ) * mixedChartSpin u z.1 z.2 i
  have hs : S ⊆ Prod.fst ⁻¹' futureCone := fun z hz =>
    (narrowBand_bounds hm hδm (Metric.ball_subset_closedBall (show z.1 ∈
      Metric.ball (m, (0 : Space3)) δ from hz))).1
  have hF : ContinuousOn F S :=
    continuousOn_const.mul ((continuousOn_mixedChartSpin hu i).mono hs)
  have hmeas : Measurable (S.piecewise F (fun _ => 0)) :=
    hF.measurable_piecewise continuousOn_const (measurable_fst Metric.isOpen_ball.measurableSet)
  convert hmeas using 1
  funext z
  by_cases hz : z ∈ S
  · have h : ‖z.1 - (m, (0 : Space3))‖ < δ := Metric.mem_ball.mp hz
    rw [S.piecewise_eq_of_mem F _ hz]
    simp [narrowSection, restWeight, h, F]
  · have h : ¬ ‖z.1 - (m, (0 : Space3))‖ < δ := fun h => hz (Metric.mem_ball.mpr h)
    rw [S.piecewise_eq_of_notMem F _ hz]
    simp [narrowSection, restWeight, h]

private theorem bounded_narrowSection {m δ : ℝ} (hm : 0 < m) (hδm : δ < m / 4)
    {u : Angular} (hu : Continuous u) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ P a j, ‖narrowSection m δ u P a j‖ ≤ B := by
  let : CompactSpace Angle := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let K := (narrowBand m δ) ×ˢ (univ : Set Angle)
  have hK : IsCompact K := (isCompact_closedBall _ _).prod isCompact_univ
  have hc (j : Hel) : ContinuousOn (fun z : Four × Angle => ‖mixedChartSpin u z.1 z.2 j‖) K :=
    ((continuousOn_mixedChartSpin hu j).mono (fun z hz => (narrowBand_bounds hm hδm hz.1).1)).norm
  have hb (j : Hel) : ∃ B : ℝ, 0 ≤ B ∧ ∀ P ∈ narrowBand m δ, ∀ a,
      ‖mixedChartSpin u P a j‖ ≤ B := by
    let H (z : Four × Angle) := ‖mixedChartSpin u z.1 z.2 j‖
    obtain ⟨C, hC⟩ : BddAbove (H '' K) := hK.bddAbove_image (hc j)
    refine ⟨max C 0, le_max_right _ _, fun P hP a => ?_⟩
    have hPa : (P, a) ∈ K := mem_prod.mpr ⟨hP, mem_univ a⟩
    have hH : H (P, a) ≤ C := hC (mem_image_of_mem H hPa)
    exact hH.trans (le_max_left _ _)
  choose B hB hbound using hb
  let w : ℝ := (2*Real.pi)^2 / Real.sqrt (volume.real (Metric.ball (0 : Four) δ))
  refine ⟨‖w‖ * ∑ j, B j, mul_nonneg (norm_nonneg _) (Finset.sum_nonneg fun j _ => hB j), ?_⟩
  intro P a j
  by_cases h : ‖P - (m, (0 : Space3))‖ < δ
  · simp only [narrowSection, restWeight, ite_eq_left h, norm_mul, Complex.norm_real]
    exact mul_le_mul_of_nonneg_left ((hbound j P (Metric.mem_closedBall.mpr h.le) a).trans
      (Finset.single_le_sum (fun k _ => hB k) (Finset.mem_univ j))) (norm_nonneg w)
  · simp only [narrowSection, restWeight, ite_eq_right h, Complex.ofReal_zero, zero_mul, norm_zero]
    exact mul_nonneg (norm_nonneg _) (Finset.sum_nonneg fun j _ => hB j)

private theorem angularPair_narrowSection (B : AngularKernel) (m δ : ℝ)
    (u v : Angular) (P : Four) :
    angularPair B (narrowSection m δ u P) (narrowSection m δ v P) =
      (restWeight m δ P ^ 2 : ℝ) • angularPair B (mixedChartSpin u P) (mixedChartSpin v P) := by
  unfold angularPair
  simp only [narrowSection, map_mul, Complex.conj_ofReal, ← integral_smul, Complex.real_smul,
    Complex.ofReal_pow]
  congr 1
  funext b
  congr 1
  funext a
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring

/-- The angular pairing averaged with the normalized narrow total-momentum envelope. -/
def normalizedMixedAverage (c : Constants) (A : CollisionData)
    (m δ : ℝ) (u v : Angular) : ℂ :=
  ∫ P in futureCone, ((((2 * Real.pi)^4)⁻¹) * restWeight m δ P ^ 2) •
    angularPair (angularSeries (boostedOrderedSG c A false P))
      (mixedChartSpin u P) (mixedChartSpin v P)

/-- The physical narrowing comparison follows from the normalized
finite-radius chart average, with both measured screen identities. -/
private theorem measuredSG_of_normalizedMixedAverage (p : Packets x) (A : CollisionData) {t : ℝ}
    (ht : 0 < t)
    (havg : ∀ u v, AngularTest u → AngularTest v →
      let m := c.mass * Real.sqrt t
      ∀ᶠ δ in 𝓝[>] (0 : ℝ),
        ⟪p.inject 2 (mixedTest m δ v), (collision x 1 - 1) (p.inject 2 (mixedTest m δ u))⟫_ℂ =
          normalizedMixedAverage c A m δ u v) :
    MeasuredSG p t (orderedExponential c A t) := by
  intro u v hu hv m ψ
  constructor
  · have he : (fun δ => ⟪ψ v δ, (collision x 1 - 1) (ψ u δ)⟫_ℂ) =ᶠ[𝓝[>] (0 : ℝ)]
        (fun δ => normalizedMixedAverage c A m δ u v) := havg u v hu hv
    exact (tendsto_mixedAngularPair_average c A ht hu hv).congr' he.symm
  · intro a b
    exact Eventually.of_forall fun z => Eventually.of_forall fun w =>
      orderedExponential_screens c A ht z w a b

/-- The exact physical compression pairing at each positive narrow radius. -/
theorem boundedCompression_mixedTest_normalizedAverage (p : Packets x) (A : CollisionData)
    (full : Bool) (T : Op x.H) {D : ℝ}
    (hT : ∀ {f : Four → Angular} {B : ℝ},
      (∀ i, Measurable (fun z : Four × Angle => f z.1 z.2 i)) →
      (∀ P a i, ‖f P a i‖ ≤ B) → (∀ P, D < P.1 → f P = 0) →
      Ordered (cartesian c (mixedChartLabel f)) →
      Ordered (cartesian c (mixedChartLabel (mixedChartAction_of_prescription c A full f))) →
      T (p.inject 2 (mixedChartLabel f)) =
        p.inject 2 (mixedChartLabel (mixedChartAction_of_prescription c A full f)))
    {m δ : ℝ} (hD : m + δ ≤ D)
    (hm : 0 < m) (hδ : 0 < δ) (hδm : δ < m / 4)
    {u v : Angular} (hu : AngularTest u) (hv : AngularTest v) :
    ⟪p.inject 2 (mixedTest m δ v), (exp (Complex.I • T) - 1) (p.inject 2 (mixedTest m δ u))⟫_ℂ =
      ∫ P in futureCone, ((((2 * Real.pi)^4)⁻¹) * restWeight m δ P ^ 2) •
        angularPair (angularSeries (boostedOrderedSG c A full P))
          (mixedChartSpin u P) (mixedChartSpin v P) := by
  let e := c.G * (m ^ 2 / 4) / c.hbar
  have he : 0 < e := div_pos (mul_pos c.gravity (div_pos (pow_pos hm 2) (by norm_num))) c.quantum
  have hδ' : δ ≤ m / 2 := by linarith
  have hFu : mixedChartLabel (narrowSection m δ u) = mixedTest m δ u :=
    mixedChartLabel_mixedTest hδ' u
  have hFv : mixedChartLabel (narrowSection m δ v) = mixedTest m δ v :=
    mixedChartLabel_mixedTest hδ' v
  have hOrderedU : Ordered (cartesian c (mixedChartLabel (narrowSection m δ u))) := by
    rw [hFu]
    exact mixedTest_ordered c hm hδ hδm hu
  have hOrderedV : Ordered (cartesian c (mixedChartLabel (narrowSection m δ v))) := by
    rw [hFv]
    exact mixedTest_ordered c hm hδ hδm hv
  obtain ⟨U, hU, hUb⟩ := bounded_narrowSection hm hδm hu.1
  obtain ⟨V, hV, hVb⟩ := bounded_narrowSection hm hδm hv.1
  have hS : ∀ P ∈ narrowBand m δ, P ∈ futureCone :=
    fun _ hP => (narrowBand_bounds hm hδm hP).1
  have hE : ∀ P ∈ narrowBand m δ, P.1 ≤ m + δ :=
    fun _ hP => (narrowBand_bounds hm hδm hP).2.1
  have hMass : ∀ P ∈ narrowBand m δ, e ≤ c.G * invariantMass P ^ 2 / c.hbar := by
    intro P hP
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (narrowBand_bounds hm hδm hP).2.2 c.gravity.le) c.quantum.le
  have hzero : ∀ P ∉ narrowBand m δ, narrowSection m δ u P = 0 := by
    intro P hP
    funext a j
    simp [narrowSection, narrowBand_zero hP]
  have h := boundedCompression_mixedChart_inner p A full T hT (S := narrowBand m δ)
    (isCompact_closedBall _ _) hS (fun P hP => (hE P hP).trans hD) he hMass (f := narrowSection m δ u) (v := narrowSection m δ v)
    (measurable_narrowSection hm hδm hu.1) (measurable_narrowSection hm hδm hv.1)
    hU hV hUb (fun P _ => hVb P) hzero hOrderedU hOrderedV
  rw [← hFu, ← hFv, h]
  rw [← integral_smul]
  exact integral_congr_ae (Eventually.of_forall fun P => by
    dsimp only
    rw [angularPair_narrowSection, smul_smul])

/-- The exact physical collision pairing at each positive narrow radius. -/
theorem collision_mixedTest_normalizedAverage (p : Packets x) (A : CollisionData)
    (g : GeneratorLaw p A false) (hA : A.ratio = ratio) {m δ : ℝ}
    (hm : 0 < m) (hδ : 0 < δ) (hδm : δ < m / 4)
    {u v : Angular} (hu : AngularTest u) (hv : AngularTest v) :
    ⟪p.inject 2 (mixedTest m δ v), (collision x 1 - 1) (p.inject 2 (mixedTest m δ u))⟫_ℂ =
      normalizedMixedAverage c A m δ u v := by
  obtain ⟨hP, hE⟩ := mixedTest_inject_support p m δ u (mixedTest_ordered c hm hδ hδm hu)
  rw [sub_apply, collision_mixedPair_exp g hA hE hP, one_smul, ← sub_apply]
  exact boundedCompression_mixedTest_normalizedAverage p A false (pairCompression p A hA (m + δ) 3)
    (fun hm hb hcut hf hT => pairCompression_mixedChartAction p A g hA hm hb hcut hf hT)
    le_rfl hm hδ hδm hu hv

/-- The auxiliary collision law realizes the prescribed rest-fibre series
and its two screen identities at every positive mass parameter. -/
theorem measuredSG_auxiliary (p : Packets x) (A : CollisionData)
    (g : GeneratorLaw p A false) (hA : A.ratio = ratio) {t : ℝ} (ht : 0 < t) :
    MeasuredSG p t (orderedExponential c A t) := by
  apply measuredSG_of_normalizedMixedAverage p A ht
  intro u v hu hv m
  have hm : 0 < m := mul_pos (Real.sqrt_pos.2 (div_pos c.quantum c.gravity)) (Real.sqrt_pos.2 ht)
  filter_upwards [Ioo_mem_nhdsGT (show 0 < m / 4 by positivity)] with δ hδ
  exact collision_mixedTest_normalizedAverage p A g hA hm hδ.1 hδ.2 hu hv

theorem measuredDeflectionAgreement_auxiliary (p : Packets x) (A : CollisionData)
    (g : GeneratorLaw p A false) (hA : A.ratio = ratio) :
    MeasuredDeflectionAgreement p A := by
  intro t ht
  exact ⟨orderedExponential c A t, measuredSG_auxiliary p A g hA ht,
    (orderedExponential_spec c A ht).2.1, rfl⟩

/-- The ordered charge equation completes the auxiliary deflection law
on the same collision data and packet realization. -/
theorem deflectionLaw_auxiliary (p : Packets x) (A : CollisionData)
    (g : GeneratorLaw p A false) (hA : A.ratio = ratio)
    (hu : OrderedChargeEquation c A) : DeflectionLaw p A :=
  (deflectionLaw_iff_measuredAgreement p A hu).2 (measuredDeflectionAgreement_auxiliary p A g hA)

end QG.Scalar.Scattering
