import QG.Scalar.Scattering.Collision.Generators.FixedTotalQuarticWickLimit
import QG.Scalar.Scattering.Collision.Occupation.FixedTotalMiddleEvolution

/-! Strong convergence of the physical trial quartic on the common occupation core. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal BigOperators InnerProductSpace Topology

namespace QG.Scalar.Scattering
open ScalarModel Boson Recognition Spectral

open private quarticWickTerm from QG.Scalar.Scattering.Collision.Generators.FixedTotalQuarticWickLimit
open private fixedTotalTrialQuarticBlock_sum from QG.Scalar.Scattering.Collision.Generators.FixedTotalTrialPairCore
open private fixedTotalLifted_eq_zero_of_incoming from QG.Scalar.Scattering.Collision.Occupation.FixedTotalOccupationPairing
open private occupationSumWave_ae_zero from QG.Scalar.Scattering.Collision.Occupation.FixedTotalOccupationCore

local notation "RestSum" => FixedTotalOccupationSum (1,0) unitOccupationTotal_future
local notation "RestCore" => fixedTotalFiniteOccupations (1,0) unitOccupationTotal_future
local notation "μ" n => fixedTotalSpectatorMeasure 0 0 n (1,0)

private theorem eventually_norm_sub_sum_bound {I J V : Type*} {f : Filter I}
    (s : Finset J) (w : V → ℝ) (F : J → I → V → ℂ) (G : J → V → ℂ)
    (h : ∀ j (η : ℝ), 0 < η → ∀ᶠ a in f, ∀ v, ‖F j a v - G j v‖ ≤ η * w v)
    (hw : ∀ v, 0 ≤ w v) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ a in f, ∀ v, ‖(∑ j ∈ s, F j a v) - (∑ j ∈ s, G j v)‖ ≤ η * w v := by
  classical
  induction s using Finset.induction_on generalizing η with
  | empty =>
    exact Eventually.of_forall fun _ v => by
      simpa using mul_nonneg hη.le (hw v)
  | insert j s hj ih =>
    filter_upwards [h j (η/2) (half_pos hη), ih (half_pos hη)] with a ha hs
    intro v
    rw [Finset.sum_insert hj, Finset.sum_insert hj, add_sub_add_comm]
    refine (norm_add_le _ _).trans ((add_le_add (ha v) (hs v)).trans_eq ?_)
    rw [← add_mul, add_halves]

private theorem eventually_fixedTotalLifted_quartic_formError {I : Type*} {f : Filter I}
    [f.IsCountablyGenerated] (A : CollisionData) (c : Constants) (β : ℝ → ℝ)
    (hmβ : Measurable β) (hcβ : ContinuousOn β (Ioi 0)) {B : ℝ} (hB : ∀ t > 0, |β t| ≤ B)
    {P : I → Four} {Q : Four} (hP : ∀ a, P a ∈ futureCone) (hQ : Q ∈ futureCone)
    (hPQ : Tendsto P f (𝓝 Q)) (n : ℕ) (u : RestSum) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ a in f, ∀ v : RestSum,
      ‖fixedTotalLifted (trialQuarticBlock A c β) (P a) 0 0 n
          (fixedTotalOccupationSumWave (fixedTotalOccupationSumUnitary (P a) (hP a) u))
          (fixedTotalOccupationSumWave (fixedTotalOccupationSumUnitary (P a) (hP a) v)) -
        fixedTotalLifted (trialQuarticBlock A c β) Q 0 0 n
          (fixedTotalOccupationSumWave (fixedTotalOccupationSumUnitary Q hQ u))
          (fixedTotalOccupationSumWave (fixedTotalOccupationSumUnitary Q hQ v))‖ ≤ η * ‖v‖ := by
  let d : ℂ := ((Real.sqrt ((2+n).factorial * (2+n).factorial : ℝ) /
    (n.factorial * Real.sqrt ((2 : ℕ).factorial * (2 : ℕ).factorial : ℝ))) : ℝ)
  let J (R : Four) (v : RestSum) (i j : Spins 2) (k : Spins n)
      (r l : Spins (2+(0+n))) : ℂ := ∫ z, quarticWickTerm A c β n u v i j k l r R z ∂μ n
  have hi (i j : Spins 2) (k : Spins n) (r l : Spins (2+(0+n))) {δ : ℝ} (hδ : 0 < δ) :
      ∀ᶠ a in f, ∀ v : RestSum, ‖J (P a) v i j k r l - J Q v i j k r l‖ ≤ δ * ‖v‖ := by
    filter_upwards [eventually_fixedTotalQuarticCoeff_formError A c β hmβ hcβ hB
      hP hQ hPQ n i j k l r (u (0+n)) hδ] with a ha
    intro v
    have hp : Integrable (quarticWickTerm A c β n u v i j k l r (P a)) (μ n) :=
      integrable_fixedTotalQuarticCoeff A c β hmβ hB n i j k l r (u (0+n)) (v (0+n)) (hP a)
    have hq : Integrable (quarticWickTerm A c β n u v i j k l r Q) (μ n) :=
      integrable_fixedTotalQuarticCoeff A c β hmβ hB n i j k l r (u (0+n)) (v (0+n)) hQ
    dsimp only [J]
    rw [← integral_sub hp hq]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) v (0+n)) hδ.le)
    simp only [quarticWickTerm, fixedTotalOccupationSumWave]
    have h := ha (v (0+n))
    simp only [mul_sub, sub_mul] at h
    exact h
  let δ := η / (‖d‖ + 1)
  have hδ : 0 < δ := div_pos hη (by positivity)
  have hs : ∀ᶠ a in f, ∀ v : RestSum,
      ‖(∑ i, ∑ j, ∑ k, ∑ r, ∑ l, J (P a) v i j k r l) -
        (∑ i, ∑ j, ∑ k, ∑ r, ∑ l, J Q v i j k r l)‖ ≤ δ * ‖v‖ := by
    refine eventually_norm_sub_sum_bound _ norm _ _ (fun i _ h₁ => ?_) norm_nonneg hδ
    refine eventually_norm_sub_sum_bound _ norm _ _ (fun j _ h₂ => ?_) norm_nonneg h₁
    refine eventually_norm_sub_sum_bound _ norm _ _ (fun k _ h₃ => ?_) norm_nonneg h₂
    refine eventually_norm_sub_sum_bound _ norm _ _ (fun r _ h₄ => ?_) norm_nonneg h₃
    exact eventually_norm_sub_sum_bound _ norm _ _ (fun l _ h₅ => hi i j k r l h₅) norm_nonneg h₄
  filter_upwards [hs] with a ha
  intro v
  rw [fixedTotalLifted_quartic_eq_restTerms A c β hmβ hB n u v (hP a),
    fixedTotalLifted_quartic_eq_restTerms A c β hmβ hB n u v hQ]
  change ‖d * (∑ i, ∑ j, ∑ k, ∑ r, ∑ l, J (P a) v i j k r l) -
    d * (∑ i, ∑ j, ∑ k, ∑ r, ∑ l, J Q v i j k r l)‖ ≤ η * ‖v‖
  rw [← mul_sub, norm_mul]
  refine (mul_le_mul_of_nonneg_left (ha v) (norm_nonneg _)).trans ?_
  have hd : ‖d‖ * δ ≤ η := by
    calc
      _ ≤ (‖d‖+1) * δ := mul_le_mul_of_nonneg_right (by linarith) hδ.le
      _ = η := by rw [mul_comm]; exact div_mul_cancel₀ η (by positivity)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hd (norm_nonneg _)

/-- The same occupation cutoff works after transport to every future total. -/
def fixedTotalQuarticPhysicalCoreVector (P : Four) (hP : P ∈ futureCone) (u : RestCore) :
    fixedTotalFiniteOccupations P hP :=
  ⟨fixedTotalOccupationSumUnitary P hP u.val,
    (fixedTotalOccupationSumUnitary_finite_iff P hP u.val).mpr u.property⟩

private theorem fixedTotalQuarticCoreElement_eq_sum (A : CollisionData) (c : Constants)
    (β : ℝ → ℝ) {P : Four} {hP : P ∈ futureCone}
    (u v : fixedTotalFiniteOccupations P hP) {N : ℕ} (hu : ∀ m > N, u.val m = 0) :
    fixedTotalOccupationCoreElement (trialQuarticBlock A c β) u v =
      ∑ n ∈ Finset.range (N+1), fixedTotalLifted (trialQuarticBlock A c β) P 0 0 n
        (fixedTotalOccupationSumWave u.val) (fixedTotalOccupationSumWave v.val) := by
  let L := max N v.property.choose
  have hNL : N ≤ L := le_max_left _ _
  have hu' (m) (hm : L < m) := hu m (hNL.trans_lt hm)
  have hv' (m) (hm : L < m) := v.property.choose_spec m ((le_max_right _ _).trans_lt hm)
  rw [fixedTotalOccupationCoreElement_eq _ u v hu' hv', fixedTotalTrialQuarticBlock_sum]
  symm
  change ∑ n ∈ Finset.range (N+1), fixedTotalLifted (trialPrescribedBlock A c β) P 0 0 n
    (fixedTotalOccupationSumWave u.val) (fixedTotalOccupationSumWave v.val) = _
  apply Finset.sum_subset (Finset.range_subset_range.mpr (Nat.succ_le_succ hNL))
  intro n _ hn
  have hn' : N < n := Nat.lt_of_not_ge fun h => hn (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr h))
  exact fixedTotalLifted_eq_zero_of_incoming _ 0 0 n P _ _
    (occupationSumWave_ae_zero u.val (0+n) (hu (0+n) (by simpa only [Nat.zero_add] using hn')))

/-- For each fixed input on the common unit-rest core, the transported
quartic Wick form converges uniformly against output tests of norm at most one. -/
theorem eventually_fixedTotalQuarticCore_formError {I : Type*} {f : Filter I}
    [f.IsCountablyGenerated] (A : CollisionData) (c : Constants) (β : ℝ → ℝ)
    (hmβ : Measurable β) (hcβ : ContinuousOn β (Ioi 0)) {B : ℝ} (hB : ∀ t > 0, |β t| ≤ B)
    {P : I → Four} {Q : Four} (hP : ∀ a, P a ∈ futureCone) (hQ : Q ∈ futureCone)
    (hPQ : Tendsto P f (𝓝 Q)) (u : RestCore) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ a in f, ∀ v : RestCore,
      ‖fixedTotalOccupationCoreElement (trialQuarticBlock A c β)
          (fixedTotalQuarticPhysicalCoreVector (P a) (hP a) u)
          (fixedTotalQuarticPhysicalCoreVector (P a) (hP a) v) -
        fixedTotalOccupationCoreElement (trialQuarticBlock A c β)
          (fixedTotalQuarticPhysicalCoreVector Q hQ u)
          (fixedTotalQuarticPhysicalCoreVector Q hQ v)‖ ≤ η * ‖v.val‖ := by
  obtain ⟨N, hN⟩ := u.property
  let F (R : Four) (hR : R ∈ futureCone) (n : ℕ) (v : RestCore) :=
    fixedTotalLifted (trialQuarticBlock A c β) R 0 0 n
      (fixedTotalOccupationSumWave (fixedTotalOccupationSumUnitary R hR u.val))
      (fixedTotalOccupationSumWave (fixedTotalOccupationSumUnitary R hR v.val))
  have he (R : Four) (hR : R ∈ futureCone) (v : RestCore) :
      fixedTotalOccupationCoreElement (trialQuarticBlock A c β)
        (fixedTotalQuarticPhysicalCoreVector R hR u) (fixedTotalQuarticPhysicalCoreVector R hR v) =
        ∑ n ∈ Finset.range (N+1), F R hR n v := by
    apply fixedTotalQuarticCoreElement_eq_sum
    intro m hm
    change fixedTotalOccupationSumUnitary R hR u.val m = 0
    rw [fixedTotalOccupationSumUnitary_apply, hN m hm]
    exact (fixedTotalOccupationUnitary m R hR).map_zero
  have hn (n : ℕ) (δ : ℝ) (hδ : 0 < δ) :
      ∀ᶠ a in f, ∀ v : RestCore, ‖F (P a) (hP a) n v - F Q hQ n v‖ ≤ δ * ‖v.val‖ :=
    (eventually_fixedTotalLifted_quartic_formError A c β hmβ hcβ hB hP hQ hPQ n u.val hδ).mono
      fun _ h v => h v.val
  filter_upwards [eventually_norm_sub_sum_bound (Finset.range (N+1)) (fun v : RestCore => ‖v.val‖)
    (fun n a v => F (P a) (hP a) n v) (fun n v => F Q hQ n v) hn (fun _ => norm_nonneg _) hη]
    with a ha
  intro v
  rw [he, he]
  exact ha v

local notation "RestHilbert" => fixedTotalOccupationSumHilbert (1,0) unitOccupationTotal_future

private theorem norm_le_of_dense_inner (x : (RestHilbert).E) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ v : RestCore, ‖⟪(v : (RestHilbert).E), x⟫_ℂ‖ ≤ r * ‖v.val‖) : ‖x‖ ≤ r := by
  let D : Set (RestHilbert).E := {v | ‖⟪v, x⟫_ℂ‖ ≤ r * ‖v‖}
  have hD : IsClosed D := isClosed_le (continuous_id.inner continuous_const).norm
    (continuous_const.mul continuous_norm)
  have hsub : (RestCore : Set (RestHilbert).E) ⊆ D := fun v hv => h ⟨v,hv⟩
  have hall : x ∈ D := closure_minimal hsub hD
    (dense_fixedTotalFiniteOccupations (1,0) unitOccupationTotal_future x)
  by_cases hx : x = 0
  · simpa [hx] using hr
  · change ‖⟪x, x⟫_ℂ‖ ≤ r * ‖x‖ at hall
    rw [inner_self_eq_norm_sq_to_K, norm_pow] at hall
    change ‖((‖x‖ : ℝ) : ℂ)‖ ^ 2 ≤ r * ‖x‖ at hall
    rw [Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), pow_two] at hall
    exact le_of_mul_le_mul_right hall (norm_pos_iff.mpr hx)

/-- Transport the physical partial operator's action on the finite-occupation
core back to the common unit-rest Hilbert sum. -/
def fixedTotalRestQuarticCoreAction (P : Four) (hP : P ∈ futureCone)
    (T : PartialOp (fixedTotalOccupationSumHilbert P hP))
    (hD : fixedTotalFiniteOccupations P hP ≤ T.domain) (u : RestCore) : RestSum :=
  let w := fixedTotalQuarticPhysicalCoreVector P hP u
  (fixedTotalOccupationSumUnitary P hP).symm (T ⟨w.val, hD w.property⟩)

private theorem inner_fixedTotalRestQuarticCoreAction (A : CollisionData) (c : Constants)
    (β : ℝ → ℝ) (P : Four) (hP : P ∈ futureCone)
    (T : PartialOp (fixedTotalOccupationSumHilbert P hP))
    (hD : fixedTotalFiniteOccupations P hP ≤ T.domain)
    (hT : ∀ u v : fixedTotalFiniteOccupations P hP,
      ⟪(v.val : (fixedTotalOccupationSumHilbert P hP).E), T ⟨u.val,hD u.property⟩⟫_ℂ =
        fixedTotalOccupationCoreElement (trialQuarticBlock A c β) u v) (u v : RestCore) :
    ⟪v.val, fixedTotalRestQuarticCoreAction P hP T hD u⟫_ℂ =
      fixedTotalOccupationCoreElement (trialQuarticBlock A c β)
        (fixedTotalQuarticPhysicalCoreVector P hP u) (fixedTotalQuarticPhysicalCoreVector P hP v) := by
  let e := fixedTotalOccupationSumUnitary P hP
  change ⟪v.val, e.symm _⟫_ℂ = _
  rw [← e.inner_map_map, LinearIsometryEquiv.apply_symm_apply]
  exact hT (fixedTotalQuarticPhysicalCoreVector P hP u)
    (fixedTotalQuarticPhysicalCoreVector P hP v)

/-- The physical trial quartic generators converge strongly at every vector
of their common finite-occupation core when the future totals converge. The
physical realizations can be taken from the exact quartic graph-core theorem. -/
theorem fixedTotalRestQuarticCoreAction_tendsto {I : Type*} {f : Filter I}
    [f.IsCountablyGenerated] (A : CollisionData) (c : Constants) (β : ℝ → ℝ)
    (hmβ : Measurable β) (hcβ : ContinuousOn β (Ioi 0)) {B : ℝ} (hB : ∀ t > 0, |β t| ≤ B)
    {P : I → Four} {Q : Four} (hP : ∀ a, P a ∈ futureCone) (hQ : Q ∈ futureCone)
    (hPQ : Tendsto P f (𝓝 Q))
    {T : ∀ a, PartialOp (fixedTotalOccupationSumHilbert (P a) (hP a))}
    {R : PartialOp (fixedTotalOccupationSumHilbert Q hQ)}
    (hD : ∀ a, fixedTotalFiniteOccupations (P a) (hP a) ≤ (T a).domain)
    (hE : fixedTotalFiniteOccupations Q hQ ≤ R.domain)
    (hT : ∀ a (u v : fixedTotalFiniteOccupations (P a) (hP a)),
      ⟪(v.val : (fixedTotalOccupationSumHilbert (P a) (hP a)).E), T a ⟨u.val,hD a u.property⟩⟫_ℂ =
        fixedTotalOccupationCoreElement (trialQuarticBlock A c β) u v)
    (hR : ∀ u v : fixedTotalFiniteOccupations Q hQ,
      ⟪(v.val : (fixedTotalOccupationSumHilbert Q hQ).E), R ⟨u.val,hE u.property⟩⟫_ℂ =
        fixedTotalOccupationCoreElement (trialQuarticBlock A c β) u v) (u : RestCore) :
    Tendsto (fun a => fixedTotalRestQuarticCoreAction (P a) (hP a) (T a) (hD a) u) f
      (𝓝 (fixedTotalRestQuarticCoreAction Q hQ R hE u)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [eventually_fixedTotalQuarticCore_formError A c β hmβ hcβ hB hP hQ hPQ u
    (half_pos hε)] with a ha
  rw [dist_eq_norm]
  refine lt_of_le_of_lt (norm_le_of_dense_inner _ (half_pos hε).le ?_) (half_lt_self hε)
  intro v
  rw [inner_sub_right, inner_fixedTotalRestQuarticCoreAction A c β _ _ _ _ (hT a),
    inner_fixedTotalRestQuarticCoreAction A c β _ _ _ _ hR]
  exact ha v

/-- At each signed time the physical quartic Stone evolution converges
strongly after transport to the common unit-rest Hilbert sum. -/
theorem fixedTotalRestQuarticGroup_tendsto {I : Type*} {f : Filter I}
    [f.IsCountablyGenerated] (A : CollisionData) (c : Constants) (β : ℝ → ℝ)
    (hmβ : Measurable β) (hcβ : ContinuousOn β (Ioi 0)) {B : ℝ} (hB : ∀ t > 0, |β t| ≤ B)
    {P : I → Four} {Q : Four} (hP : ∀ a, P a ∈ futureCone) (hQ : Q ∈ futureCone)
    (hPQ : Tendsto P f (𝓝 Q))
    {S : ∀ a, Spectrum (fixedTotalOccupationSumHilbert (P a) (hP a))}
    {R : Spectrum (fixedTotalOccupationSumHilbert Q hQ)}
    {G : ∀ a, BoundedInteraction.Group (fixedTotalOccupationSumHilbert (P a) (hP a))}
    {W : BoundedInteraction.Group (fixedTotalOccupationSumHilbert Q hQ)}
    (hS : ∀ a, Stone (S a) (G a).U) (hR : Stone R W.U)
    (hC : IsGraphCore R.operator (fixedTotalFiniteOccupations Q hQ))
    (hD : ∀ a, fixedTotalFiniteOccupations (P a) (hP a) ≤ (S a).operator.domain)
    (hE : fixedTotalFiniteOccupations Q hQ ≤ R.operator.domain)
    (hM : ∀ a (u v : fixedTotalFiniteOccupations (P a) (hP a)),
      ⟪(v.val : (fixedTotalOccupationSumHilbert (P a) (hP a)).E),
        (S a).operator ⟨u.val,hD a u.property⟩⟫_ℂ =
          fixedTotalOccupationCoreElement (trialQuarticBlock A c β) u v)
    (hM₀ : ∀ u v : fixedTotalFiniteOccupations Q hQ,
      ⟪(v.val : (fixedTotalOccupationSumHilbert Q hQ).E),
        R.operator ⟨u.val,hE u.property⟩⟫_ℂ =
          fixedTotalOccupationCoreElement (trialQuarticBlock A c β) u v)
    (t : ℝ) (u : RestSum) :
    Tendsto (fun a => (fixedTotalRestGroup (P a) (hP a) (G a)).U t u) f
      (𝓝 ((fixedTotalRestGroup Q hQ W).U t u)) := by
  apply fixedTotalRestGroup_tendsto hP hQ hS hR hC hD hE _ t u
  intro z
  exact fixedTotalRestQuarticCoreAction_tendsto A c β hmβ hcβ hB hP hQ hPQ
    (T := fun a => (S a).operator) (R := R.operator) hD hE hM hM₀ z

end QG.Scalar.Scattering
