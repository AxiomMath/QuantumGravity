import QG.Scalar.Fields.Reconstruction.StrongMetricSourceCoeff
import QG.Scalar.Geometry.Dirichlet.StrongAction

/-! Strong analytic representation of the exact compact scalar source action. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace Topology

namespace QG.Scalar.Fields
open QG.ScalarModel QG.Geometry QG.Approximation QG.Canonical QG.Canonical.BH.RegularFlow QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 500000

def sourceRateIndex : SourceRate → RateIndex
  | none => .inr (.inr (.inl ()))
  | some i => .inr (.inr (.inr (.inl i)))

def strongSourceRate (c : Constants) (i : SourceRate) : StrongMetricInput →L[ℝ] Rate :=
  fieldRate c (sourceRateIndex i) ∘L ContinuousLinearMap.fst ℝ FieldInput StrongMetricTensor

def scalarSourceRate (y : Amp) (x : Space3) : SourceRate → ℝ
  | none => velocity y sc x
  | some i => partialD (position y sc) i x

theorem strongSourceRate_ae (c : Constants) {y : Amp} (hy : SmoothEnergy y) (p : Auxiliary 2)
    (r : StrongMetricTensor) (i : SourceRate) :
    ⇑(rateValue (strongSourceRate c i ((coordinates 2 y, p), r))) =ᵐ[volume]
      fun x => scalarSourceRate y x i := by
  change ⇑(rateValue (fieldRate c (sourceRateIndex i) (coordinates 2 y, p))) =ᵐ[volume] _
  exact (fieldRate_ae c hy p (sourceRateIndex i)).trans (EventuallyEq.of_eq (by
    funext x
    cases i <;> rfl))

theorem scalarHamiltonian_sourceRate (y : Amp) (g : Tensor) (x : Space3) :
    scalarHamiltonian y g x = ∑ i, ∑ j,
      scalarSourceEntry g i j * scalarSourceRate y x i * scalarSourceRate y x j := by
  let N := lapseOf g
  let v := Real.sqrt (spatialBlock g).det
  let π := velocity y sc x
  let d := fun i => partialD (position y sc) i x
  let G := (spatialBlock g)⁻¹
  let V := shiftOf g
  have hs : π * (∑ i, V i * d i) = ∑ i, V i * π * d i := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hg : N * (v / 2 * (∑ i, ∑ j, G i j * d i * d j)) =
      ∑ i, ∑ j, N * (v / 2) * G i j * d i * d j := by
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  simp only [Fintype.sum_option, scalarSourceEntry, scalarSourceRate, zero_mul, zero_add,
    scalarHamiltonian]
  change N * (π ^ 2 / (2 * v) + v / 2 * (∑ i, ∑ j, G i j * d i * d j)) + π * (∑ i, V i * d i) =
    (N / (2 * v) * π * π + ∑ i, V i * π * d i) + ∑ i, ∑ j, N * (v / 2) * G i j * d i * d j
  rw [mul_add, hs, hg]
  ring

/-- Subtract the unperturbed coefficient at the same field and auxiliary values. -/
def sourceEntryDifference (c : Constants) (p : StrongMetricInput) (x : Space3) (i j : SourceRate) :=
  scalarSourceEntry (strongSourceMetric c p x) i j -
    scalarSourceEntry (strongSourceMetric c (p.1, 0) x) i j

theorem sourceEntryDifference_coefficient (c : Constants) (i j : SourceRate) :
    Coefficient (fun p x => sourceEntryDifference c p x i j) := by
  have ha : AnalyticAt ℝ (fun p : StrongMetricInput => (p.1, (0 : StrongMetricTensor))) 0 :=
    analyticAt_fst.prod analyticAt_const
  have hb : Coefficient (fun (p : StrongMetricInput) x =>
      scalarSourceEntry (strongSourceMetric c (p.1, 0) x) i j) :=
    Coefficient.comp (Y := StrongMetricInput) (scalarSourceEntry_coefficient c i j) ha rfl
  exact (scalarSourceEntry_coefficient c i j).sub hb

theorem source_expand (c : Constants) {y : Amp} (hy : SmoothEnergy y) (p : Auxiliary 2)
    (r : StrongMetricTensor) (x : Space3) :
    Energy.source c y (realizeMetricSource r) (realizeAux p) x = ∑ i, ∑ j,
      sourceEntryDifference c ((coordinates 2 y, p), r) x i j *
        scalarSourceRate y x i * scalarSourceRate y x j := by
  simp only [Energy.source, scalarHamiltonian_sourceRate, sourceEntryDifference,
    strongSourceMetric_recover c hy, realizeMetricSource_zero, add_zero, sub_mul,
    Finset.sum_sub_distrib]

set_option backward.isDefEq.respectTransparency false in
theorem strongMetricCorrection (c : Constants) :
    ∃ A : StrongMetricInput → ℝ, AnalyticAt ℝ A 0 ∧ (∀ r, A (0, r) = 0) ∧
      ∃ ε > (0 : ℝ), AnalyticOnNhd ℝ A (Metric.ball 0 ε) ∧
        ∀ y p r, SmoothEnergy y → xNorm 2 y + ‖p‖ + ‖r‖ < ε →
          Integrable (Energy.source c y (realizeMetricSource r) (realizeAux p)) ∧
          A ((coordinates 2 y, p), r) =
            ∫ x, Energy.source c y (realizeMetricSource r) (realizeAux p) x := by
  have hmul (i j : SourceRate) :=
    (sourceEntryDifference_coefficient c i j).times_rate (strongSourceRate c i)
  choose P hP _ _ hPae using hmul
  let A : StrongMetricInput → ℝ := fun z => ∑ i, ∑ j,
    ⟪rateValue (P i j z), rateValue (strongSourceRate c j z)⟫_ℝ
  have hfst : AnalyticAt ℝ (fun z : StrongMetricInput => z.1) 0 := analyticAt_fst
  have hL (j : SourceRate) : AnalyticAt ℝ (fun z : StrongMetricInput =>
      rateValue (strongSourceRate c j z)) 0 := by
    let L : FieldInput →L[ℝ] RealL2 := rateValue ∘L fieldRate c (sourceRateIndex j)
    have h : AnalyticAt ℝ (L : FieldInput → RealL2) 0 := L.analyticAt 0
    change AnalyticAt ℝ (fun z : StrongMetricInput => L z.1) 0
    exact h.comp (f := fun z : StrongMetricInput => z.1) hfst
  have hR (i j : SourceRate) : AnalyticAt ℝ (fun z => rateValue (P i j z)) 0 :=
    (rateValue.analyticAt (P i j 0)).comp (f := P i j) (hP i j)
  have hA : AnalyticAt ℝ A 0 := by
    apply Finset.analyticAt_fun_sum
    intro i _
    apply Finset.analyticAt_fun_sum
    intro j _
    exact ((innerSL ℝ : RealL2 →L[ℝ] RealL2 →L[ℝ] ℝ).analyticAt_bilinear _).comp
      ((hR i j).prod (hL j))
  have hall : ∀ᶠ z in 𝓝 (0 : StrongMetricInput), AnalyticAt ℝ A z ∧ ∀ i j,
      ⇑(rateValue (P i j z)) =ᵐ[volume] fun x =>
        sourceEntryDifference c z x i j * rateValue (strongSourceRate c i z) x :=
    hA.eventually_analyticAt.and (eventually_all.mpr fun i => eventually_all.mpr (hPae i))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hall
  refine ⟨A, hA, fun r => by simp [A, strongSourceRate], ε, hε,
    fun z hz => (hball hz).1, fun y p r hy hsmall => ?_⟩
  let z : StrongMetricInput := ((coordinates 2 y, p), r)
  have hz : dist z 0 < ε := by
    rw [dist_zero_right, Prod.norm_def, Prod.norm_def]
    have h₀ : xNorm 2 y + ‖p‖ ≤ xNorm 2 y + ‖p‖ + ‖r‖ :=
      le_add_of_nonneg_right (norm_nonneg r)
    have h₁ : ‖coordinates 2 y‖ ≤ xNorm 2 y + ‖p‖ :=
      (coordinates_norm_le_xNorm (hy 2)).trans (le_add_of_nonneg_right (norm_nonneg p))
    have h₂ : ‖p‖ ≤ xNorm 2 y + ‖p‖ := le_add_of_nonneg_left (Real.sqrt_nonneg _)
    have h₃ : ‖r‖ ≤ xNorm 2 y + ‖p‖ + ‖r‖ :=
      le_add_of_nonneg_left (add_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
    exact (max_le ((max_le h₁ h₂).trans h₀) h₃).trans_lt hsmall
  let T (i j : SourceRate) (x : Space3) := sourceEntryDifference c z x i j *
    scalarSourceRate y x i * scalarSourceRate y x j
  have hprod (i j : SourceRate) : (fun x => rateValue (P i j z) x * rateValue (strongSourceRate c j z) x)
      =ᵐ[volume] T i j := by
    filter_upwards [(hball hz).2 i j, strongSourceRate_ae c hy p r i,
      strongSourceRate_ae c hy p r j] with x h₁ h₂ h₃
    change rateValue (strongSourceRate c i z) x = scalarSourceRate y x i at h₂
    change rateValue (strongSourceRate c j z) x = scalarSourceRate y x j at h₃
    simp only [T, h₁, h₂, h₃]
  have hint (i j : SourceRate) : Integrable (T i j) :=
    ((Lp.memLp (rateValue (P i j z))).integrable_mul
      (Lp.memLp (rateValue (strongSourceRate c j z)))).congr (hprod i j)
  have he : Energy.source c y (realizeMetricSource r) (realizeAux p) =
      fun x => ∑ i, ∑ j, T i j x := funext (source_expand c hy p r)
  rw [he]
  refine ⟨integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint i j, ?_⟩
  change (∑ i, ∑ j, ⟪rateValue (P i j z), rateValue (strongSourceRate c j z)⟫_ℝ) =
    ∫ x, ∑ i, ∑ j, T i j x
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint i j]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ fun j _ => hint i j]
  apply Finset.sum_congr rfl
  intro j _
  rw [L2.inner_def]
  exact integral_congr_ae (by simpa only [Real.inner_apply] using hprod i j)

/-- The canonical sourced action is the sum of the installed zero-source
action and the exact analytic scalar Legendre correction. -/
theorem strongMetricAction (c : Constants) :
    ∃ A : StrongMetricInput → ℝ, AnalyticAt ℝ A 0 ∧ A 0 = 0 ∧
      ∃ ε > (0 : ℝ), AnalyticOnNhd ℝ A (Metric.ball 0 ε) ∧
        ∀ y p r, SmoothEnergy y → xNorm 2 y + ‖p‖ + ‖r‖ < ε →
          (∀ f ∈ auxFields (realizeAux p), ∀ n : ℕ, ContDiff ℝ n f) →
          A ((coordinates 2 y, p), r) = Energy.action c y (realizeMetricSource r) (realizeAux p) := by
  obtain ⟨A₀, hA₀, ha₀, r₀, hr₀, hzero, _⟩ :=
    strongAction_of_coefficients c (fieldRateCoefficient c)
  obtain ⟨S, hS, hs, r₁, hr₁, _, hsource⟩ := strongMetricCorrection c
  let A := fun z : StrongMetricInput => A₀ z.1 + S z
  have hfst : AnalyticAt ℝ (fun z : StrongMetricInput => z.1) 0 := analyticAt_fst
  have h_base : AnalyticAt ℝ (fun z : StrongMetricInput => A₀ z.1) 0 :=
    hA₀.comp (f := fun z : StrongMetricInput => z.1) hfst
  have hA : AnalyticAt ℝ A 0 := h_base.fun_add hS
  obtain ⟨r₂, hr₂, ha⟩ := hA.exists_ball_analyticOnNhd
  have hS₀ : S 0 = 0 := hs 0
  refine ⟨A, hA, by simp [A, ha₀, hS₀], min (min r₀ r₁) r₂, lt_min (lt_min hr₀ hr₁) hr₂,
    fun z hz => ha z (Metric.ball_subset_ball (min_le_right _ _) hz), fun y p r hy hsmall hp => ?_⟩
  have hsmall' := hsmall.trans_le (min_le_left _ _)
  have h₀ : xNorm 2 y + ‖p‖ < r₀ :=
    ((le_add_of_nonneg_right (norm_nonneg r)).trans_lt hsmall').trans_le (min_le_left _ _)
  have h₁ := hsmall'.trans_le (min_le_right _ _)
  dsimp only [A]
  rw [hzero y p hy h₀ hp, (hsource y p r hy h₁).2]
  simp only [Energy.action, Energy.source_off c y 0 (realizeAux p) _ rfl, integral_zero, add_zero]

end QG.Scalar.Fields
