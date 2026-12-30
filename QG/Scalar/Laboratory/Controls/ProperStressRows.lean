import QG.Scalar.Laboratory.Controls.CarrierProperClocks

/-! Proper averages on the common transported column domain. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical Topology

namespace QG.Scalar.Laboratory
open ScalarModel ScalarModel.Lab Canonical.AppliedStress

variable {c : Constants} {x : Realized c} {R : Smoothing} {C d : ℝ}
  {I : Set ℝ} {g : Metric4} {p : Four}
  {T : Table x R C d I g} {L : Clock R I d g p} {ρ : Width d}

private theorem clockKernel_integrable (L : Clock R I d g p) : Integrable L.kernel := by
  have hs : HasCompactSupport L.kernel :=
    HasCompactSupport.intro (isCompact_Icc : IsCompact (Icc (-(d/4)) (d/4))) fun s h =>
      image_eq_zero_of_notMem_tsupport (fun hmem => h (Ioo_subset_Icc_self (L.unit.2.1 hmem)))
  exact ((L.unit.1 0).continuous).integrable_of_hasCompactSupport hs

private theorem integrand_linear_add (i j : Index)
    (u v : transported x p.1 L.kernel L.date) :
    properIntegrand T L ρ i j (u + v) = fun s =>
      properIntegrand T L ρ i j u s + properIntegrand T L ρ i j v s := by
  funext s
  by_cases hs : s ∈ tsupport L.kernel
  · have hcol : onColumn L (u + v) s hs = onColumn L u s hs + onColumn L v s hs :=
      Subtype.ext (map_add (x.wait (L.date s - p.1)) _ _)
    simp only [properIntegrand, dite_eq_left hs, appliedAt, hcol, map_add, smul_add]
  · simp [properIntegrand, hs]

private theorem integrand_linear_smul (i j : Index) (a : ℂ)
    (v : transported x p.1 L.kernel L.date) :
    properIntegrand T L ρ i j (a • v) = fun s => a • properIntegrand T L ρ i j v s := by
  funext s
  by_cases hs : s ∈ tsupport L.kernel
  · have hcol : onColumn L (a • v) s hs = a • onColumn L v s hs :=
      Subtype.ext (map_smul (x.wait (L.date s - p.1)) _ _)
    simp only [properIntegrand, dite_eq_left hs, appliedAt, hcol, map_smul, smul_comm (L.kernel s) a]
  · simp [properIntegrand, hs]

/-- On each physical history and at each fixed resolution, measurable
spectral cuts give the actual Bochner proper average. The uniform bound
on the transported graph norms is for the whole marked integration
segment. The result keeps the exact unit-mass clock and the fixed rows. -/
theorem properAverage_of_cut_measurable {M : ℝ} (hM : 0 ≤ M)
    (hGraph : GraphBound T ρ M)
    (hWeight : ∀ v : transported x p.1 L.kernel L.date, ∃ W ≥ (0 : ℝ),
      ∀ s hs, weight x (onColumn L v s hs) ≤ W)
    (hMeas : ∀ i j v k, AEStronglyMeasurable (cutIntegrand T L ρ i j v k) volume) :
    ∃ A : Average T L ρ,
      ∀ i j (v : transported x p.1 L.kernel L.date) {W : ℝ}, 0 ≤ W →
        (∀ s hs, weight x (onColumn L v s hs) ≤ W) →
        ‖A.map i j v‖ ≤ M * W ∧
          Tendsto (fun n => ∫ s, cutIntegrand T L ρ i j v n s) atTop (𝓝 (A.map i j v)) := by
  have hk : Integrable L.kernel := clockKernel_integrable L
  have hk₀ (s : ℝ) : 0 ≤ L.kernel s := L.unit.2.2.1 s
  have hLim i j v := fun s => cutIntegrand_tendsto T L ρ i j v s
  have hm i j v : AEStronglyMeasurable (properIntegrand T L ρ i j v) volume :=
    aestronglyMeasurable_of_tendsto_ae atTop (hMeas i j v)
      (Eventually.of_forall (hLim i j v))
  have hcut (i j : Index) (v : transported x p.1 L.kernel L.date) {W : ℝ}
      (hW : 0 ≤ W) (h : ∀ s hs, weight x (onColumn L v s hs) ≤ W) (k : ℕ) (s : ℝ) :
      ‖cutIntegrand T L ρ i j v k s‖ ≤ L.kernel s * (M * W) := by
    by_cases hs : s ∈ tsupport L.kernel
    · rw [cutIntegrand, dite_eq_left hs, norm_smul, LinearIsometryEquiv.norm_map,
        Real.norm_of_nonneg (hk₀ s)]
      exact mul_le_mul_of_nonneg_left
        (((hGraph _ _ _ _ _).1 k).trans (mul_le_mul_of_nonneg_left (h s hs) hM)) (hk₀ s)
    · rw [cutIntegrand, dite_eq_right hs, norm_zero]
      exact mul_nonneg (hk₀ s) (mul_nonneg hM hW)
  have hrow (i j : Index) (v : transported x p.1 L.kernel L.date) {W : ℝ}
      (hW : 0 ≤ W) (h : ∀ s hs, weight x (onColumn L v s hs) ≤ W) (s : ℝ) :
      ‖properIntegrand T L ρ i j v s‖ ≤ L.kernel s * (M * W) :=
    le_of_tendsto ((hLim i j v s).norm) (Eventually.of_forall fun k => hcut i j v hW h k s)
  have hi i j (v : transported x p.1 L.kernel L.date) :
      Integrable (properIntegrand T L ρ i j v) := by
    obtain ⟨W, hW, hw⟩ := hWeight v
    exact (hk.mul_const (M * W)).mono' (hm i j v)
      (Eventually.of_forall fun s => hrow i j v hW hw s)
  let A : Average T L ρ := {
    map := fun i j => {
      toFun := fun v => ∫ s, properIntegrand T L ρ i j v s
      map_add' := fun u v => by
        rw [integrand_linear_add, integral_add (hi i j u) (hi i j v)]
      map_smul' := fun a v => by
        rw [integrand_linear_smul, integral_smul]
        rfl }
    integrable := hi
    value := fun _ _ _ => rfl }
  refine ⟨A, fun i j v W hW hw => ⟨?_, ?_⟩⟩
  · calc
      ‖A.map i j v‖ ≤ ∫ s, L.kernel s * (M * W) :=
        norm_integral_le_of_norm_le (hk.mul_const _) (Eventually.of_forall fun s => hrow i j v hW hw s)
      _ = M * W := by rw [integral_mul_const, L.unit.2.2.2, one_mul]
  · exact A.cut_tendsto i j v (hMeas i j v) (hk.mul_const _)
      (fun k => Eventually.of_forall (hcut i j v hW hw k))

/-- Make the applied history once the split-row table and its
transported graph estimates are available at the chosen clocks. -/
def appliedHistory_of_cut_measurable
    (clocks : ∀ p : Four, p.1 ∈ I → Clock R I d g p)
    (hGraph : ∀ ρ, ∃ M ≥ (0 : ℝ), GraphBound T ρ M)
    (hWeight : ∀ (p : Four) (hp : p.1 ∈ I)
      (v : transported x p.1 (clocks p hp).kernel (clocks p hp).date),
      ∃ W ≥ (0 : ℝ), ∀ s hs, weight x (onColumn (clocks p hp) v s hs) ≤ W)
    (hMeas : ∀ (p : Four) (hp : p.1 ∈ I) (ρ : Width d) (i j : Index)
      (v : transported x p.1 (clocks p hp).kernel (clocks p hp).date) (k : ℕ),
      AEStronglyMeasurable (cutIntegrand T (clocks p hp) ρ i j v k) volume) :
    History x R C d I g where
  table := T
  clock := clocks
  mean p hp ρ := by
    let hTable := (hGraph ρ).choose_spec
    exact (properAverage_of_cut_measurable hTable.1 hTable.2 (hWeight p hp) (hMeas p hp ρ)).choose
  bound := hGraph

private theorem idle_measurable_of_columns (F : ℝ → Idle x.H ℕ)
    (hF : ∀ n, AEStronglyMeasurable (fun s => F s n) volume) :
    AEStronglyMeasurable F volume := by
  let sums : ℕ → ℝ → Idle x.H ℕ :=
    fun N s => ∑ n ∈ Finset.range N, lp.single 2 n (F s n)
  apply aestronglyMeasurable_of_tendsto_ae atTop (f := sums)
  · intro N
    exact (Finset.range N).aestronglyMeasurable_fun_sum fun n _ =>
      (lp.singleContinuousLinearMap ℂ _ 2 n).continuous.comp_aestronglyMeasurable (hF n)
  · exact Eventually.of_forall fun s =>
      (lp.hasSum_single (by simp : (2 : ENNReal) ≠ ⊤) (F s)).tendsto_sum_nat

/-- The reached square rows exist from the common fifth-power bound
and measurable scalar-indexed cut columns. All tensor entries keep
the same presentations, times and spectral cut. -/
theorem squareRows_of_cut_measurable {σ : State x.H} (D : ReachedColumns L σ)
    {M : ℝ} (hGraph : GraphBound T ρ M) (i j : Index)
    (hMeas : ∀ k n, AEStronglyMeasurable (cutIntegrand T L ρ i j (D.col n) k) volume) :
    Nonempty (SquareRows T L D ρ i j) := by
  let F (k : Option ℕ) (n : ℕ) (s : ℝ) :=
    match k with
    | some k => cutIntegrand T L ρ i j (D.col n) k s
    | none => properIntegrand T L ρ i j (D.col n) s
  have hF (k : Option ℕ) (s : ℝ) : Memℓp (fun n => F k n s) 2 := by
    apply memℓp_gen
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    by_cases hs : s ∈ tsupport L.kernel
    · apply Summable.of_nonneg_of_le (fun _ => sq_nonneg _) _ <|
        (D.graph s hs).1.mul_left ((‖L.kernel s‖ * M)^2)
      intro n
      rw [← mul_pow]
      apply pow_le_pow_left₀ (norm_nonneg _) _ _
      cases k with
      | none =>
        simp only [F, properIntegrand, dite_eq_left hs, norm_smul, LinearIsometryEquiv.norm_map]
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (hGraph _ _ _ _ _).2 (norm_nonneg _)
      | some k =>
        simp only [F, cutIntegrand, dite_eq_left hs, norm_smul, LinearIsometryEquiv.norm_map]
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left ((hGraph _ _ _ _ _).1 k) (norm_nonneg _)
    · cases k <;> simp [F, cutIntegrand, properIntegrand, hs]
  refine ⟨⟨fun k s => ⟨_, hF (some k) s⟩, fun s => ⟨_, hF none s⟩,
    fun _ _ _ => rfl, fun _ _ => rfl, fun k => ?_⟩⟩
  exact idle_measurable_of_columns _ (hMeas k)

end QG.Scalar.Laboratory
