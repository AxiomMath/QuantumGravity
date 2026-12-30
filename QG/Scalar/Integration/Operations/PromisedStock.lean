import QG.Witness.HistoryBounds
import QG.Witness.IdleHistories
import QG.Recognition.StateInclusion

/-! Strong convergence of preparations gives a uniform error over all
joint stocks with the same promised marginal. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace Topology

namespace QG.Scalar.Integration

open QG.ScalarModel QG.Recognition QG.Witness

variable {H K L : Hilbert} {R ι : Type} {l : Filter ι}

/-- The squared column norm after applying a bounded map to the promised
stock. -/
def promisedStockEnergy (τ : State H) (A : Between H K) : ℝ :=
  ∑' n, ‖A (τ.vec n)‖ ^ 2

private theorem operatorEnergy_hasSum (τ : State H) (A : Between H K) :
    HasSum (fun n => ‖A (τ.vec n)‖ ^ 2) (τ.read (A.adjoint.comp A)).re := by
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
    inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, Complex.ofReal_re] using
    Complex.hasSum_re (readSum τ (A.adjoint.comp A))

theorem promisedStockEnergy_eq_read (τ : State H) (A : Between H K) :
    promisedStockEnergy τ A = (τ.read (A.adjoint.comp A)).re :=
  (operatorEnergy_hasSum τ A).tsum_eq

private theorem amplify_adjoint_comp_self (R : Type) [Countable R] (A : Between H K) :
    (amplify R A).adjoint.comp (amplify R A) = amplify R (A.adjoint.comp A) := by
  apply operatorDiag (H := joint H R)
  intro v
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
    ← (lp.hasSum_inner (𝕜 := ℂ) (amplify R A v) (amplify R A v)).tsum_eq,
    ← (lp.hasSum_inner (𝕜 := ℂ) v (amplify R (A.adjoint.comp A) v)).tsum_eq]
  exact tsum_congr fun j => (ContinuousLinearMap.adjoint_inner_right A (v j) (A (v j))).symm

/-- The joint column energy of the amplified map is completely specified
by the promised marginal. -/
theorem amplifiedStockEnergy_hasSum [Countable R] {ρ : Density (Idle H R)} {τ : State H}
    (hρ : HasMarginal ρ τ) (A : Between H K) :
    HasSum (fun n => ‖amplify R A (ρ.vec n)‖ ^ 2) (promisedStockEnergy τ A) := by
  have h := operatorEnergy_hasSum (H := joint H R) (K := joint K R) ρ (amplify R A)
  rwa [amplify_adjoint_comp_self R A, marginalIff.mp hρ, ← promisedStockEnergy_eq_read] at h

/-- A stock-dependent error with no dependence on the idle system. -/
def promisedStockError (τ : State H) (J₁ J₂ : Iso H K) : ℝ :=
  2 * Real.sqrt (promisedStockEnergy τ (J₁.toContinuousLinearMap - J₂.toContinuousLinearMap))

private theorem includeDensity_vec_norm (J : Iso H K) (ρ : Density (Idle H R)) (n : ℕ) :
    ‖(includeDensity J ρ).vec n‖ = ‖ρ.vec n‖ := by
  have he (j : R) : ‖amplify R J.toContinuousLinearMap (ρ.vec n) j‖ = ‖ρ.vec n j‖ :=
    J.norm_map (ρ.vec n j)
  exact le_antisymm (lp.norm_mono (by norm_num) fun j => (he j).le)
    (lp.norm_mono (by norm_num) fun j => (he j).ge)

private theorem includeDensity_vec_sub (J₁ J₂ : Iso H K) (ρ : Density (Idle H R)) (n : ℕ) :
    (includeDensity J₁ ρ).vec n - (includeDensity J₂ ρ).vec n =
      amplify R (J₁.toContinuousLinearMap - J₂.toContinuousLinearMap) (ρ.vec n) :=
  lp.ext (funext fun _ => rfl)

/-- The predual error of two preparations admits a single bound for every
joint stock with the promised marginal, including entangled stocks. -/
theorem includeDensity_predual_le_promisedStock [Countable R] (J₁ J₂ : Iso H K)
    {τ : State H} {ρ : Density (Idle H R)} (hρ : HasMarginal ρ τ) :
    predual (includeDensity J₁ ρ) (includeDensity J₂ ρ) ≤ promisedStockError τ J₁ J₂ := by
  let A := J₁.toContinuousLinearMap - J₂.toContinuousLinearMap
  have hs := amplifiedStockEnergy_hasSum hρ A
  have hgap : Summable (squareGap (includeDensity J₁ ρ) (includeDensity J₂ ρ)) := by
    refine Summable.of_nonneg_of_le (fun n => by unfold squareGap; positivity) ?_
      (ρ.trace_one.summable.mul_left 4)
    intro n
    have hb := (norm_sub_le ((includeDensity J₁ ρ).vec n) ((includeDensity J₂ ρ).vec n))
    simp only [includeDensity_vec_norm] at hb
    unfold squareGap
    rw [includeDensity_vec_norm, includeDensity_vec_norm]
    exact (mul_le_mul_of_nonneg_left hb (by positivity)).trans_eq (by ring)
  apply (predualGap _ _ hgap).trans
  apply le_of_tendsto hgap.hasSum
  apply Eventually.of_forall
  intro s
  have hρs : ∑ n ∈ s, ‖ρ.vec n‖ ^ 2 ≤ 1 :=
    (ρ.trace_one.summable.sum_le_tsum s (fun _ _ => sq_nonneg _)).trans_eq ρ.trace_one.tsum_eq
  have hs' : ∑ n ∈ s, ‖amplify R A (ρ.vec n)‖ ^ 2 ≤ promisedStockEnergy τ A :=
    (hs.summable.sum_le_tsum s (fun _ _ => sq_nonneg _)).trans_eq hs.tsum_eq
  calc
    _ = 2 * ∑ n ∈ s, ‖ρ.vec n‖ * ‖amplify R A (ρ.vec n)‖ := by
      simp only [squareGap, includeDensity_vec_sub, includeDensity_vec_norm,
        ← two_mul, mul_assoc, Finset.mul_sum, A]
    _ ≤ 2 * (Real.sqrt (∑ n ∈ s, ‖ρ.vec n‖ ^ 2) *
        Real.sqrt (∑ n ∈ s, ‖amplify R A (ρ.vec n)‖ ^ 2)) :=
      mul_le_mul_of_nonneg_left (Real.sum_mul_le_sqrt_mul_sqrt s _ _) zero_le_two
    _ ≤ 2 * (Real.sqrt 1 * Real.sqrt (promisedStockEnergy τ A)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul (Real.sqrt_le_sqrt hρs)
        (Real.sqrt_le_sqrt hs') (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) zero_le_two
    _ = promisedStockError τ J₁ J₂ := by simp [promisedStockError, A]

/-- Strong convergence on each fixed vector suffices. The summable
dominator is four times the squared column norm of the promised stock. -/
theorem promisedStockError_tendsto_of_gap (τ : State H) {J₁ J₂ : ι → Iso H K}
    (h : ∀ v, Tendsto (fun i => ‖J₁ i v - J₂ i v‖) l (𝓝 0)) :
    Tendsto (fun i => promisedStockError τ (J₁ i) (J₂ i)) l (𝓝 0) := by
  let A := fun i => (J₁ i).toContinuousLinearMap - (J₂ i).toContinuousLinearMap
  have hterm (n : ℕ) : Tendsto (fun i => ‖A i (τ.vec n)‖ ^ 2) l (𝓝 (0 : ℝ)) := by
    simpa only [A, sub_apply, LinearIsometry.coe_toContinuousLinearMap,
      zero_pow (by decide : 2 ≠ 0)] using (h (τ.vec n)).pow 2
  have hbound (i : ι) (n : ℕ) : ‖‖A i (τ.vec n)‖ ^ 2‖ ≤ 4 * ‖τ.vec n‖ ^ 2 := by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    calc
      _ ≤ (‖τ.vec n‖ + ‖τ.vec n‖) ^ 2 := by
        apply pow_le_pow_left₀ (norm_nonneg _) _ 2
        simpa only [A, sub_apply, LinearIsometry.coe_toContinuousLinearMap,
          LinearIsometry.norm_map] using norm_sub_le (J₁ i (τ.vec n)) (J₂ i (τ.vec n))
      _ = _ := by ring
  have hl : Tendsto (fun i => promisedStockEnergy τ (A i)) l (𝓝 0) := by
    simpa only [promisedStockEnergy, tsum_zero] using
      tendsto_tsum_of_dominated_convergence (τ.trace_one.summable.mul_left 4)
        (g := fun _ => 0) hterm (.of_forall hbound)
  simpa only [promisedStockError, A, Real.sqrt_zero, mul_zero] using hl.sqrt.const_mul 2

theorem promisedStockError_tendsto (τ : State H) {J : ι → Iso H K} {J₀ : Iso H K}
    (h : ∀ v, Tendsto (fun i => J i v) l (𝓝 (J₀ v))) :
    Tendsto (fun i => promisedStockError τ (J i) J₀) l (𝓝 0) :=
  promisedStockError_tendsto_of_gap τ fun v => by
    simpa only [sub_self, norm_zero] using ((h v).sub_const (J₀ v)).norm

/-- One error bound covers all dates in the tested set and all idle systems
with the actual marginal. Both preparation maps may depend on the date. -/
theorem promisedStockError_uniform {T : Set ℝ} (τ : State H)
    {J₁ : ι → ℝ → Iso H K} {J₂ : ℝ → Iso H K}
    (h : ∀ v, TendstoUniformlyOn (fun i t => J₁ i t v) (fun t => J₂ t v) l T) :
    TendstoUniformlyOn (fun i t => promisedStockError τ (J₁ i t) (J₂ t))
      (fun _ => 0) l T := by
  have hgap (v : H.E) : Tendsto (fun p : ι × ℝ => ‖J₁ p.1 p.2 v - J₂ p.2 v‖)
      (l ×ˢ 𝓟 T) (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    apply eventually_prod_principal_iff.mpr
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp (h v) ε hε] with i hi t ht
    rw [dist_zero_right, Real.norm_of_nonneg (norm_nonneg _), ← dist_eq_norm, dist_comm]
    exact hi t ht
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  exact eventually_prod_principal_iff.mp
    (Metric.tendsto_nhds.mp (promisedStockError_tendsto_of_gap τ hgap) ε hε) |>.mono
      fun _ hεDate _ hT => by simpa only [dist_comm] using hεDate _ hT

theorem includeDensity_predual_eventually {J : ι → Iso H K} {J₀ : Iso H K}
    (h : ∀ v, Tendsto (fun i => J i v) l (𝓝 (J₀ v))) (τ : State H) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ (R : Type) [Countable R] (ρ : Density (Idle H R)), HasMarginal ρ τ →
      predual (includeDensity (J i) ρ) (includeDensity J₀ ρ) < ε := by
  filter_upwards [(promisedStockError_tendsto τ h).eventually (gt_mem_nhds hε)] with i hi
  exact fun _ _ _ hρ => (includeDensity_predual_le_promisedStock (J i) J₀ hρ).trans_lt hi

/-- The same error controls every weakly measurable reading of the full
record after one common instrument, with the spectator still present. -/
theorem promisedStock_readingBound {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [StandardBorelSpace X] [StandardBorelSpace Y] [Countable R]
    (I : Instrument K L X Y) (s : X) (J₁ J₂ : Iso H K)
    {τ : State H} {ρ : Density (Idle H R)} (hρ : HasMarginal ρ τ) :
    ReadingBound (advance (initial s (includeDensity J₁ ρ)) (extendInstrument R I))
      (advance (initial s (includeDensity J₂ ρ)) (extendInstrument R I))
      (promisedStockError τ J₁ J₂) :=
  (ReadingBound.initialBound s (includeDensity_predual_le_promisedStock J₁ J₂ hρ)).next
    (extendInstrument R I)

end QG.Scalar.Integration
