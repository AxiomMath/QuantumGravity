import QG.Scalar.Scattering.Collision.Mixed.MixedBoostedKernel
import QG.Scalar.Scattering.Collision.Angular.AngularOperator
import QG.Scalar.Scattering.Collision.Mixed.MixedTotalAverage
import Mathlib.Analysis.Normed.Group.Tannery

/-! Continuity and the narrowing limit of the mixed angular pairing. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ComplexConjugate ENNReal Topology

namespace QG.Scalar.Scattering
open ScalarModel

local instance mixedAngularLimitPhaseFinite : IsFiniteMeasure phaseTwo := by
  unfold phaseTwo solid
  exact Measure.smul_finite _ ENNReal.ofReal_ne_top

theorem measurable_boostedFibre (c : Constants) (A : CollisionData) (adjusted : Bool)
    (P : Four) (i j : Hel) : Measurable (fun z : Angle × Angle =>
      boostedOrderedSG c A adjusted P z.1 z.2 i j) := by
  let F (z : Four × (Angle × Angle)) := boostedOrderedSG c A adjusted z.1 z.2.1 z.2.2 i j
  let f : Angle × Angle → Four × (Angle × Angle) := Prod.mk P
  have hF : Measurable F := measurable_boostedOrderedSG c A adjusted i j
  have hf : Measurable f := measurable_prodMk_left
  change Measurable (F ∘ f)
  exact hF.comp hf

private theorem continuousAt_angularPower_of_rows
    {B : Four → AngularKernel} {P₀ : Four} {C : ℝ} (hC : 0 ≤ C)
    (hm : ∀ P i j, Measurable (fun z : Angle × Angle => B P z.1 z.2 i j))
    (hB : ∀ᶠ P in 𝓝 P₀, ∀ v u i j, ‖B P v u i j‖ ≤ C)
    (n : ℕ) (v u : Angle)
    (hv : ∀ᵐ w ∂phaseTwo, ∀ i j, ContinuousAt (fun P => B P v w i j) P₀)
    (hu : ∀ᵐ w ∂phaseTwo, ∀ i j, ContinuousAt (fun P => angularPower (B P) n w u i j) P₀)
    (i j : Hel) : ContinuousAt (fun P => angularPower (B P) (n + 1) v u i j) P₀ := by
  let G (P : Four) (w : Angle) := ∑ a : Hel, B P v w i a * angularPower (B P) n w u a j
  let D := C * (9 * phaseTwo.real univ * C) ^ n
  have hG (P : Four) : Measurable (G P) := by
    refine Finset.measurable_fun_sum _ fun a _ => ?_
    have h₁ := (hm P i a).comp (measurable_prodMk_left (x := v))
    have h₂ := (measurable_angularPower (hm P) n a j).comp (measurable_prodMk_right (y := u))
    exact h₁.mul h₂
  change Tendsto (fun P => ∫ w, G P w ∂phaseTwo) (𝓝 P₀) (𝓝 (∫ w, G P₀ w ∂phaseTwo))
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => 9 * (C * D))
    (Eventually.of_forall fun P => (hG P).aestronglyMeasurable) ?_ (integrable_const _) ?_
  · filter_upwards [hB] with P hP
    exact Eventually.of_forall fun w => calc
      ‖G P w‖ ≤ ∑ a : Hel, ‖B P v w i a * angularPower (B P) n w u a j‖ := norm_sum_le _ _
      _ ≤ ∑ _a : Hel, C * D := Finset.sum_le_sum fun a _ => by
        rw [norm_mul]
        exact mul_le_mul (hP v w i a) (norm_angularPower_le hP n w u a j) (norm_nonneg _) hC
      _ = _ := by simp [Fintype.card_prod, Hel, Axis]
  · filter_upwards [hv, hu] with w h₁ h₂
    exact tendsto_finsetSum _ fun a _ => (h₁ i a).mul (h₂ a j)

private theorem ae_continuousAt_angularPower {B : Four → AngularKernel}
    {P₀ : Four} (hm : ∀ P i j, Measurable (fun z : Angle × Angle => B P z.1 z.2 i j))
    (hb : ∀ᵐ z : Angle × Angle ∂phaseTwo.prod phaseTwo, ∀ i j,
      ContinuousAt (fun P => B P z.1 z.2 i j) P₀) {C : ℝ} (hC : 0 ≤ C)
    (hB : ∀ᶠ P in 𝓝 P₀, ∀ v u i j, ‖B P v u i j‖ ≤ C) (n : ℕ) :
    (∀ᵐ v ∂phaseTwo, ∀ᵐ u ∂phaseTwo, ∀ i j, ContinuousAt
      (fun P => angularPower (B P) n v u i j) P₀) ∧
    (∀ᵐ u ∂phaseTwo, ∀ᵐ v ∂phaseTwo, ∀ i j, ContinuousAt
      (fun P => angularPower (B P) n v u i j) P₀) := by
  have hrow := Measure.ae_ae_of_ae_prod hb
  have hcol := Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hb)
  induction n with
  | zero => exact ⟨hrow, hcol⟩
  | succ n ih =>
    constructor
    · filter_upwards [hrow] with v hv
      filter_upwards [ih.2] with u hu
      exact continuousAt_angularPower_of_rows hC hm hB n v u hv hu
    · filter_upwards [ih.2] with u hu
      filter_upwards [hrow] with v hv
      exact continuousAt_angularPower_of_rows hC hm hB n v u hv hu

private theorem ae_continuousAt_angularSeries {B : Four → AngularKernel}
    {P₀ : Four} (hm : ∀ P i j, Measurable (fun z : Angle × Angle => B P z.1 z.2 i j))
    (hb : ∀ᵐ z : Angle × Angle ∂phaseTwo.prod phaseTwo, ∀ i j,
      ContinuousAt (fun P => B P z.1 z.2 i j) P₀) {C : ℝ} (hC : 0 ≤ C)
    (hB : ∀ᶠ P in 𝓝 P₀, ∀ v u i j, ‖B P v u i j‖ ≤ C) :
    ∀ᵐ v ∂phaseTwo, ∀ᵐ u ∂phaseTwo, ∀ i j, ContinuousAt
      (fun P => angularSeries (B P) v u i j) P₀ := by
  have hp (n : ℕ) := (ae_continuousAt_angularPower hm hb hC hB n).1
  filter_upwards [ae_all_iff.mpr hp] with v hv
  filter_upwards [ae_all_iff.mpr hv] with u hu
  intro i j
  let K := 9 * phaseTwo.real univ * C
  have hK : 0 ≤ K := by dsimp [K]; positivity
  refine tendsto_tsum_of_dominated_convergence ((Real.summable_pow_div_factorial K).mul_left C)
    (fun n => ((hu n i j).const_mul (Complex.I ^ (n + 1))).div_const _) ?_
  filter_upwards [hB] with P hP n
  simp only [norm_div, norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul, Complex.norm_natCast]
  rw [← mul_div_assoc]
  have hfac : (n.factorial : ℝ) ≤ ((n + 1).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_le (Nat.le_succ n)
  exact div_le_div₀ (mul_nonneg hC (pow_nonneg hK _))
    (norm_angularPower_le hP n v u i j) (by positivity) hfac

private theorem continuousAt_chartSpin {u : Angular} (hu : Continuous u) (i : Hel)
    {z : Four × Angle} (hz : z.1 ∈ futureCone) :
    ContinuousAt (fun q : Four × Angle => mixedChartSpin u q.1 q.2 i) z := by
  have hO : IsOpen (Prod.fst ⁻¹' futureCone : Set (Four × Angle)) :=
    isOpen_futureCone.preimage continuous_fst
  exact (continuousOn_mixedChartSpin hu i).continuousAt (hO.mem_nhds hz)

private theorem continuousAt_mixedAngularSpin {u : Angular} (hu : Continuous u) {P₀ : Four}
    (hP₀ : P₀ ∈ futureCone) (a : Angle) (i : Hel) :
    ContinuousAt (fun P => mixedChartSpin u P a i) P₀ := by
  let F (z : Four × Angle) := mixedChartSpin u z.1 z.2 i
  let f (P : Four) := (P, a)
  have hc : ContinuousAt F (P₀, a) := continuousAt_chartSpin hu i hP₀
  have hp : ContinuousAt f P₀ := continuousAt_id.prodMk continuousAt_const
  change ContinuousAt (F ∘ f) P₀
  exact hc.comp_of_eq hp rfl

private theorem continuous_mixedAngularSpin {u : Angular} (hu : Continuous u) {P : Four}
    (hP : P ∈ futureCone) (i : Hel) : Continuous (fun a => mixedChartSpin u P a i) := by
  rw [continuous_iff_continuousAt]
  intro a
  let F (z : Four × Angle) := mixedChartSpin u z.1 z.2 i
  let f (b : Angle) := (P, b)
  have hc : ContinuousAt F (P, a) := continuousAt_chartSpin hu i hP
  have hp : ContinuousAt f a := continuousAt_const.prodMk continuousAt_id
  change ContinuousAt (F ∘ f) a
  exact hc.comp_of_eq hp rfl

private theorem mixedAngularSpin_locally_bounded {u : Angular} (hu : Continuous u) {P₀ : Four}
    (hP₀ : P₀ ∈ futureCone) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ P in 𝓝 P₀, ∀ a i,
      ‖mixedChartSpin u P a i‖ ≤ C := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (isOpen_futureCone.mem_nhds hP₀)
  let K := Metric.closedBall P₀ (r / 2)
  have hK : K ⊆ futureCone := (Metric.closedBall_subset_ball (half_lt_self hr)).trans hball
  have hcompact : IsCompact K := isCompact_closedBall _ _
  let : CompactSpace Angle := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have hfinite (i : Hel) : ∃ C : ℝ, 0 ≤ C ∧ ∀ P ∈ K, ∀ a,
      ‖mixedChartSpin u P a i‖ ≤ C := by
    let F (z : Four × Angle) := ‖mixedChartSpin u z.1 z.2 i‖
    have hc : ContinuousOn F (K ×ˢ (univ : Set Angle)) :=
      (continuousOn_mixedChartSpin hu i).norm.mono (fun _ h => hK h.1)
    obtain ⟨C, hC⟩ := (hcompact.prod isCompact_univ).bddAbove_image hc
    refine ⟨max C 0, le_max_right _ _, fun P hP a => ?_⟩
    change F (P, a) ≤ max C 0
    exact (hC (mem_image_of_mem F (mem_prod.mpr ⟨hP, mem_univ a⟩))).trans (le_max_left _ _)
  choose C hC hbound using hfinite
  refine ⟨∑ i, C i, Finset.sum_nonneg (fun i _ => hC i), ?_⟩
  filter_upwards [Metric.closedBall_mem_nhds P₀ (half_pos hr)] with P hP a i
  exact (hbound i P hP a).trans (Finset.single_le_sum (fun j _ => hC j) (Finset.mem_univ i))

/-- The angular pairing of the exact series is continuous in the total
momentum throughout the open future timelike cone. -/
theorem continuousAt_mixedAngularPair_of_kernel {B : Four → AngularKernel}
    {P₀ : Four} (hP₀ : P₀ ∈ futureCone) {u v : Angular} (hu : AngularTest u) (hv : AngularTest v)
    (hm : ∀ P i j, Measurable (fun z : Angle × Angle => B P z.1 z.2 i j))
    (hcont : ∀ᵐ z : Angle × Angle ∂phaseTwo.prod phaseTwo, ∀ i j,
      ContinuousAt (fun P => B P z.1 z.2 i j) P₀)
    {C : ℝ} (hC : 0 ≤ C)
    (hkernel : ∀ᶠ P in 𝓝 P₀, ∀ b a j i, ‖B P b a j i‖ ≤ C) :
    ContinuousAt (fun P => angularPair (angularSeries (B P))
      (mixedChartSpin u P) (mixedChartSpin v P)) P₀ := by
  obtain ⟨U, hU, hUbound⟩ := mixedAngularSpin_locally_bounded hu.1 hP₀
  obtain ⟨V, hV, hVbound⟩ := mixedAngularSpin_locally_bounded hv.1 hP₀
  let M := C * Real.exp (9 * phaseTwo.real univ * C)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  let D := 9 * (9 * (V * M * U))
  let F (P : Four) (z : Angle × Angle) := ∑ j : Hel, ∑ i : Hel,
    conj (mixedChartSpin v P z.1 j) * angularSeries (B P) z.1 z.2 j i *
      mixedChartSpin u P z.2 i
  have hFm (P : Four) (hP : P ∈ futureCone) : Measurable (F P) := by
    refine Finset.measurable_fun_sum _ fun j _ => Finset.measurable_fun_sum _ fun i _ => ?_
    let L (b : Angle) := conj (mixedChartSpin v P b j)
    let R (a : Angle) := mixedChartSpin u P a i
    let K (z : Angle × Angle) := angularSeries (B P) z.1 z.2 j i
    have hL : Measurable L := (Complex.continuous_conj.comp (continuous_mixedAngularSpin hv.1 hP j)).measurable
    have hR : Measurable R := (continuous_mixedAngularSpin hu.1 hP i).measurable
    have hK : Measurable K := measurable_angularSeries (hm P) j i
    change Measurable (fun z : Angle × Angle => (L ∘ Prod.fst) z * K z * (R ∘ Prod.snd) z)
    exact ((hL.comp measurable_fst).mul hK).mul (hR.comp measurable_snd)
  have hFbound : ∀ᶠ P in 𝓝 P₀, ∀ b a, ‖F P (b, a)‖ ≤ D := by
    filter_upwards [hkernel, hUbound, hVbound] with P hP hUP hVP b a
    calc
      ‖F P (b, a)‖ ≤ ∑ j : Hel, ∑ i : Hel, ‖conj (mixedChartSpin v P b j) *
          angularSeries (B P) b a j i * mixedChartSpin u P a i‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
      _ ≤ ∑ _j : Hel, ∑ _i : Hel, V * M * U :=
        Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => by
          rw [norm_mul, norm_mul, Complex.norm_conj]
          exact mul_le_mul (mul_le_mul (hVP b j) (norm_angularSeries_le hP b a j i)
            (norm_nonneg _) hV) (hUP a i) (norm_nonneg _) (mul_nonneg hV hM)
      _ = D := by simp [D, Fintype.card_prod, Hel, Axis]
  have hmeas : ∀ᶠ P in 𝓝 P₀, Measurable (F P) :=
    (show ∀ᶠ P in 𝓝 P₀, P ∈ futureCone from isOpen_futureCone.mem_nhds hP₀).mono hFm
  change Tendsto (fun P => ∫ b, ∫ a, F P (b, a) ∂phaseTwo ∂phaseTwo)
    (𝓝 P₀) (𝓝 (∫ b, ∫ a, F P₀ (b, a) ∂phaseTwo ∂phaseTwo))
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => D * phaseTwo.real univ)
    (hmeas.mono fun P hP => hP.stronglyMeasurable.integral_prod_right' |>.aestronglyMeasurable) ?_
    (integrable_const _) ?_
  · filter_upwards [hFbound] with P hP
    exact Eventually.of_forall fun b => norm_integral_le_of_norm_le_const
      (Eventually.of_forall fun a => hP b a)
  · filter_upwards [ae_continuousAt_angularSeries hm hcont hC hkernel] with b hb
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => D)
      (hmeas.mono fun P hP => (hP.comp (measurable_prodMk_left (x := b))).aestronglyMeasurable)
      (hFbound.mono fun P hP => Eventually.of_forall (hP b)) (integrable_const _) ?_
    filter_upwards [hb] with a ha
    refine tendsto_finsetSum _ fun j _ => tendsto_finsetSum _ fun i _ => ?_
    have h := Complex.continuous_conj.continuousAt.comp_of_eq
      (continuousAt_mixedAngularSpin hv.1 hP₀ b j) rfl
    exact (h.mul (ha j i)).mul (continuousAt_mixedAngularSpin hu.1 hP₀ a i)

/-- The angular pairing of the exact series is continuous in the total
momentum throughout the open future timelike cone. -/
theorem continuousAt_mixedAngularPair (c : Constants) (A : CollisionData)
    {P₀ : Four} (hP₀ : P₀ ∈ futureCone) {u v : Angular} (hu : AngularTest u) (hv : AngularTest v) :
    ContinuousAt (fun P => angularPair (angularSeries (boostedOrderedSG c A false P))
      (mixedChartSpin u P) (mixedChartSpin v P)) P₀ := by
  obtain ⟨C, hC, hkernel⟩ := boostedOrderedSG_locally_bounded c A hP₀
  exact continuousAt_mixedAngularPair_of_kernel hP₀ hu hv (measurable_boostedFibre c A false)
    ((ae_continuousAt_boostedOrderedSG c A).mono fun _ hz => hz P₀ hP₀) hC hkernel

/-- The same pairing is integrable on a neighborhood of each timelike total. -/
theorem locally_integrable_mixedAngularPair (c : Constants) (A : CollisionData) {P₀ : Four}
    (hP₀ : P₀ ∈ futureCone) {u v : Angular} (hu : AngularTest u) (hv : AngularTest v) :
    ∃ R > (0 : ℝ), IntegrableOn (fun P => angularPair (angularSeries (boostedOrderedSG c A false P))
      (mixedChartSpin u P) (mixedChartSpin v P)) (Metric.ball P₀ R) volume := by
  let f (P : Four) := angularPair (angularSeries (boostedOrderedSG c A false P))
    (mixedChartSpin u P) (mixedChartSpin v P)
  have hc (P : Four) (hP : P ∈ futureCone) : ContinuousAt f P :=
    continuousAt_mixedAngularPair c A hP hu hv
  obtain ⟨R, hR, hball⟩ := Metric.mem_nhds_iff.mp (isOpen_futureCone.mem_nhds hP₀)
  let r := R / 2
  have hsub : Metric.closedBall P₀ r ⊆ futureCone :=
    (Metric.closedBall_subset_ball (half_lt_self hR)).trans hball
  have hcball : ContinuousOn f (Metric.closedBall P₀ r) :=
    fun P hP => (hc P (hsub hP)).continuousWithinAt
  exact ⟨r, half_pos hR, (hcball.integrableOn_compact (isCompact_closedBall _ _)).mono_set
    Metric.ball_subset_closedBall⟩

/-- The normalized four-total envelope converges to the canonical
ordered rest series paired with the original angular tests. -/
theorem tendsto_mixedAngularPair_average (c : Constants) (A : CollisionData) {t : ℝ} (ht : 0 < t)
    {u v : Angular} (hu : AngularTest u) (hv : AngularTest v) :
    let m := c.mass * Real.sqrt t
    Tendsto (fun δ => ∫ P in futureCone,
      ((((2 * Real.pi) ^ 4)⁻¹) * restWeight m δ P ^ 2) •
        angularPair (angularSeries (boostedOrderedSG c A false P))
          (mixedChartSpin u P) (mixedChartSpin v P))
      (𝓝[>] (0 : ℝ)) (𝓝 (angularPair (orderedExponential c A t) u v)) := by
  intro m
  have hm : 0 < m := mul_pos (Real.sqrt_pos.2 (div_pos c.quantum c.gravity)) (Real.sqrt_pos.2 ht)
  have hP : (m, (0 : Space3)) ∈ futureCone := by simpa [futureCone] using hm
  obtain ⟨R, hR, hi⟩ := locally_integrable_mixedAngularPair c A hP hu hv
  have h := tendsto_restWeight_average hm (continuousAt_mixedAngularPair c A hP hu hv) hR hi
  have hu' : mixedChartSpin u (m, 0) = u := funext fun a => funext (mixedChartSpin_at_rest hm hu a)
  have hv' : mixedChartSpin v (m, 0) = v := funext fun a => funext (mixedChartSpin_at_rest hm hv a)
  have hK : boostedOrderedSG c A false (m, 0) = orderedSG c A t := boostedOrderedSG_at_rest c A ht
  simpa only [hu', hv', hK, orderedExponential] using h

end QG.Scalar.Scattering
