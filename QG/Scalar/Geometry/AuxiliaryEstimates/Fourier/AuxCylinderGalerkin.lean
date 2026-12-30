import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxDevelopedSourceBudget
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Analysis.ODE.ExistUnique

/-! Fourier cutoffs and projected local evolution on the original
counting-times-Lebesgue frequency cylinder. -/

noncomputable section
open Filter MeasureTheory Metric Set QG.ScalarModel QG.Canonical
open scoped ContDiff ENNReal InnerProductSpace Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

abbrev CylinderL2 := Lp ℂ 2 phaseFrequencyMeasure

def cylinderMultiplier {w : PhaseFrequency → ℂ} {C : ℝ}
    (hw : Measurable w) (hC : ∀ p, ‖w p‖ ≤ C) : CylinderL2 →L[ℂ] CylinderL2 :=
  let h : MemLp w ∞ phaseFrequencyMeasure := memLp_top_of_bound hw.aestronglyMeasurable C
    (Eventually.of_forall hC)
  ((ContinuousLinearMap.mul ℂ ℂ).holderL phaseFrequencyMeasure ∞ 2 2) (h.toLp w)

theorem cylinderMultiplier_ae {w : PhaseFrequency → ℂ} {C : ℝ}
    (hw : Measurable w) (hC : ∀ p, ‖w p‖ ≤ C) (v : CylinderL2) :
    ⇑(cylinderMultiplier hw hC v) =ᵐ[phaseFrequencyMeasure] fun p => w p * v p := by
  let h : MemLp w ∞ phaseFrequencyMeasure := memLp_top_of_bound hw.aestronglyMeasurable C
    (Eventually.of_forall hC)
  exact ((ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (h.toLp w) v).trans
    (h.coeFn_toLp.mono fun p hp => by change h.toLp w p * v p = _; rw [hp])

theorem cylinderMultiplier_norm {w : PhaseFrequency → ℂ} {C : ℝ}
    (hw : Measurable w) (hC : ∀ p, ‖w p‖ ≤ C) : ‖cylinderMultiplier hw hC‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans (hC 0)) fun v => ?_
  apply Lp.norm_le_mul_norm_of_ae_le_mul (g := v)
  filter_upwards [cylinderMultiplier_ae hw hC v] with p hp
  rw [hp, norm_mul]
  exact mul_le_mul_of_nonneg_right (hC p) (norm_nonneg _)

/-- Unscaled envelope cutoff in the integer mode and ordinary spatial frequency. -/
def cylinderCutSet (n : ℕ) : Set PhaseFrequency :=
  {l : ℤ | |(l : ℝ)| ≤ n} ×ˢ closedBall (0 : Space3) n

theorem cylinderCutSet_measurable (n : ℕ) : MeasurableSet (cylinderCutSet n) :=
  (measurableSet_le (measurable_of_countable fun l : ℤ => |(l : ℝ)|)
    measurable_const).prod isClosed_closedBall.measurableSet

private def cylinderCutSymbol (n : ℕ) : PhaseFrequency → ℂ :=
  (cylinderCutSet n).indicator fun _ => 1

private theorem cylinderCutSymbol_bound (n : ℕ) (p : PhaseFrequency) :
    ‖cylinderCutSymbol n p‖ ≤ 1 := by
  classical
  by_cases hp : p ∈ cylinderCutSet n <;> simp [cylinderCutSymbol, hp]

/-- The same projection is orthogonal for every ordinary cylindrical Sobolev
weight, since it acts pointwise in the weighted density. -/
def cylinderCut (n : ℕ) : CylinderL2 →L[ℂ] CylinderL2 :=
  cylinderMultiplier (measurable_const.indicator (cylinderCutSet_measurable n))
    (cylinderCutSymbol_bound n)

theorem cylinderCut_ae (n : ℕ) (v : CylinderL2) :
    ⇑(cylinderCut n v) =ᵐ[phaseFrequencyMeasure] (cylinderCutSet n).indicator (⇑v) := by
  filter_upwards [cylinderMultiplier_ae
    (measurable_const.indicator (cylinderCutSet_measurable n)) (cylinderCutSymbol_bound n) v] with p hp
  classical
  change (cylinderCut n v) p = cylinderCutSymbol n p * v p at hp
  rw [hp]
  by_cases h : p ∈ cylinderCutSet n <;> simp [cylinderCutSymbol, h]

theorem cylinderCut_norm (n : ℕ) : ‖cylinderCut n‖ ≤ 1 :=
  cylinderMultiplier_norm _ (cylinderCutSymbol_bound n)

theorem cylinderCut_idem (n : ℕ) (v : CylinderL2) :
    cylinderCut n (cylinderCut n v) = cylinderCut n v := by
  apply Lp.ext
  filter_upwards [cylinderCut_ae n (cylinderCut n v), cylinderCut_ae n v] with p hp hv
  classical
  by_cases h : p ∈ cylinderCutSet n <;> simp [hp, hv, h]

theorem cylinderCut_inner (n : ℕ) (v u : CylinderL2) :
    ⟪cylinderCut n v, u⟫_ℂ = ⟪v, cylinderCut n u⟫_ℂ := by
  simp only [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [cylinderCut_ae n v, cylinderCut_ae n u] with p hp hq
  classical
  by_cases h : p ∈ cylinderCutSet n <;> simp [hp, hq, h]

private def cylinderDerivativeSymbol (Q : ℝ) (n : ℕ) (i : Axis) : PhaseFrequency → ℂ :=
  (cylinderCutSet n).indicator fun p => auxModeMultiplier Q i p.1 p.2

private theorem cylinderDerivativeSymbol_measurable (Q : ℝ) (n : ℕ) (i : Axis) :
    Measurable (cylinderDerivativeSymbol Q n i) := by
  apply Measurable.indicator _ (cylinderCutSet_measurable n)
  apply measurable_from_prod_countable_right
  intro l
  unfold auxModeMultiplier
  fun_prop

private theorem cylinderDerivativeSymbol_bound (Q : ℝ) (n : ℕ) (i : Axis) (p : PhaseFrequency) :
    ‖cylinderDerivativeSymbol Q n i p‖ ≤ (1 + |Q|) * n := by
  classical
  by_cases hp : p ∈ cylinderCutSet n
  · rw [cylinderDerivativeSymbol, indicator_of_mem hp]
    have hk : ‖p.2‖ ≤ n := by simpa [mem_closedBall, dist_eq_norm] using hp.2
    have hfreq := norm_add_le p.2 ((Q * (p.1 : ℝ)) • axis 2)
    have haxis : ‖axis (2 : Axis)‖ = 1 := by simp [axis]
    rw [norm_smul, Real.norm_eq_abs, abs_mul, haxis, mul_one] at hfreq
    exact (norm_auxModeMultiplier_le Q i p.1 p.2).trans (hfreq.trans
      ((add_le_add hk (mul_le_mul_of_nonneg_left hp.1 (abs_nonneg _))).trans_eq (by ring)))
  · rw [cylinderDerivativeSymbol, indicator_of_notMem hp, norm_zero]
    positivity

/-- The actual modulated derivative is bounded on each ordinary envelope cut.
Its cutoff bound may depend on the fixed carrier frequency. -/
def cylinderCutDerivative (Q : ℝ) (n : ℕ) (i : Axis) : CylinderL2 →L[ℂ] CylinderL2 :=
  cylinderMultiplier (cylinderDerivativeSymbol_measurable Q n i)
    (cylinderDerivativeSymbol_bound Q n i)

theorem cylinderCutDerivative_ae (Q : ℝ) (n : ℕ) (i : Axis) (v : CylinderL2) :
    ⇑(cylinderCutDerivative Q n i v) =ᵐ[phaseFrequencyMeasure]
      (cylinderCutSet n).indicator (fun p => auxModeMultiplier Q i p.1 p.2 * v p) := by
  filter_upwards [cylinderMultiplier_ae (cylinderDerivativeSymbol_measurable Q n i)
    (cylinderDerivativeSymbol_bound Q n i) v] with p hp
  rw [show (cylinderCutDerivative Q n i v) p = _ from hp]
  classical
  by_cases h : p ∈ cylinderCutSet n <;> simp [cylinderDerivativeSymbol, h]

theorem cylinderCutDerivative_norm (Q : ℝ) (n : ℕ) (i : Axis) :
    ‖cylinderCutDerivative Q n i‖ ≤ (1 + |Q|) * n :=
  cylinderMultiplier_norm _ (cylinderDerivativeSymbol_bound Q n i)

theorem cylinderCut_cutDerivative (Q : ℝ) (n : ℕ) (i : Axis) (v : CylinderL2) :
    cylinderCut n (cylinderCutDerivative Q n i v) = cylinderCutDerivative Q n i v := by
  apply Lp.ext
  filter_upwards [cylinderCut_ae n (cylinderCutDerivative Q n i v),
    cylinderCutDerivative_ae Q n i v] with p hp hv
  classical
  by_cases h : p ∈ cylinderCutSet n <;> simp [hp, hv, h]

/-- A differentiable nonlinear feedback field on the projected state admits
a two-sided local orbit in the same frequency range. -/
theorem cylinderCut_local_flow {ι : Type*} [Fintype ι] (n : ℕ)
    (F : (ι → CylinderL2) → (ι → CylinderL2)) (u₀ : ι → CylinderL2)
    (hF : ContDiffAt ℝ 1 F (fun i => cylinderCut n (u₀ i))) :
    ∃ ε > 0, ∃ u : ℝ → ι → CylinderL2,
      u 0 = (fun i => cylinderCut n (u₀ i)) ∧
      ∀ t ∈ Ioo (-ε) ε, (∀ i, cylinderCut n (u t i) = u t i) ∧
        HasDerivAt u (fun i => cylinderCut n (F (u t) i)) t := by
  let P : (ι → CylinderL2) →L[ℝ] (ι → CylinderL2) :=
    ContinuousLinearMap.pi fun i => ((cylinderCut n).restrictScalars ℝ).comp
      (ContinuousLinearMap.proj i)
  let w₀ := P u₀
  have hP (u : ι → CylinderL2) (i : ι) : P u i = cylinderCut n (u i) := rfl
  have hPP (u : ι → CylinderL2) : P (P u) = P u := by
    funext i
    simp only [hP, cylinderCut_idem]
  have hv : ContDiffAt ℝ 1 (P ∘ F) w₀ := P.contDiff.contDiffAt.comp w₀ hF
  obtain ⟨u, h₀, ε, hε, h⟩ := hv.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ 0
  simp only [zero_sub, zero_add] at h
  have hw (t : ℝ) (ht : t ∈ Ioo (-ε) ε) :
      HasDerivAt (fun s => u s - P (u s)) 0 t := by
    have hd := h t ht
    refine (hd.sub (P.hasFDerivAt.comp_hasDerivAt t hd)).congr_deriv ?_
    change P (F (u t)) - P (P (F (u t))) = 0
    rw [hPP, sub_self]
  have hzero : EqOn (fun s => u s - P (u s)) (fun _ => (0 : ι → CylinderL2)) (Ioo (-ε) ε) := by
    apply isOpen_Ioo.eqOn_of_deriv_eq (convex_Ioo _ _).isPreconnected
    · exact fun t ht => (hw t ht).differentiableAt.differentiableWithinAt
    · exact (differentiable_const (0 : ι → CylinderL2)).differentiableOn
    · intro t ht
      rw [(hw t ht).deriv, deriv_const]
    · exact ⟨neg_lt_zero.mpr hε,hε⟩
    · rw [h₀, show w₀ = P u₀ from rfl, hPP, sub_self]
  exact ⟨ε, hε, u, h₀, fun t ht =>
    ⟨fun i => congrFun (sub_eq_zero.mp (hzero ht)).symm i, h t ht⟩⟩

end QG.Scalar.Geometry.AuxiliaryPrice
