import QG.Scalar.BlackHoles.Barriers.Apertures.IncidentRecovery
import Mathlib.MeasureTheory.Function.L2Space

/-! Uniform error on the three occupied letters, including the bare letter. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null
open QG.ScalarModel.BH (Letters ordinary Radius)
open QG.Canonical.IncidentCalibration
open scoped InnerProductSpace Topology

namespace QG.Scalar.Binding

/-- The sum of squared column errors controls the squared error on every
superposition, with the coefficient norm given by Parseval. -/
theorem squared_defect_le_columns {ι E G : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    (b : OrthonormalBasis ι ℂ E) (D : E →ₗ[ℂ] G) (u : E) :
    ‖D u‖^2 ≤ ‖u‖^2 * ∑ k, ‖D (b k)‖^2 := by
  have hsum : D u = ∑ k, ⟪b k, u⟫_ℂ • D (b k) := by
    conv_lhs => rw [← b.sum_repr' u]
    rw [map_sum]
    simp only [map_smul]
  have htriangle : ‖D u‖ ≤ ∑ k, ‖⟪b k, u⟫_ℂ‖ * ‖D (b k)‖ := by
    rw [hsum]
    simpa only [norm_smul] using
      (norm_sum_le Finset.univ (fun k => ⟪b k, u⟫_ℂ • D (b k)))
  refine (pow_le_pow_left₀ (norm_nonneg _) htriangle 2).trans ?_
  simpa only [b.sum_sq_norm_inner_right] using
    (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun k => ‖⟪b k, u⟫_ℂ‖) (fun k => ‖D (b k)‖))

/-- At any radius at least two, bounding each letter to one additional
inverse power controls the whole occupied unit ball at the requested power. -/
theorem occupied_next_order {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
    (D : Letters.E →ₗ[ℂ] G) {R : ℝ} (hR : 2 ≤ R) (m : ℕ)
    (hD : ∀ k : Fin 3, ‖D (ket k)‖ ≤ (R^(m+1))⁻¹) :
    ∀ u : Letters.E, ‖u‖ ≤ 1 → ‖D u‖ ≤ (R^m)⁻¹ := by
  intro u hu
  have hpositive : 0 < R := by linarith
  have hinv : 0 ≤ (R^(m+1))⁻¹ := by positivity
  have hsum : (∑ k : Fin 3, ‖D (ket k)‖^2) ≤ 3 * ((R^(m+1))⁻¹)^2 := by
    simpa using
      (Finset.sum_le_sum (fun k (_ : k ∈ Finset.univ) =>
        pow_le_pow_left₀ (norm_nonneg _) (hD k) 2))
  have hbudget : 3 * ((R^(m+1))⁻¹)^2 ≤ ((R^m)⁻¹)^2 := by
    have hn : 0 < (R^m)⁻¹ := by positivity
    have hrr : 3 ≤ R^2 := by nlinarith
    rw [show R ^ (m+1) = R^m * R from pow_succ R m, mul_inv_rev, mul_pow]
    have hbound : 3 * (R⁻¹)^2 ≤ 1 := by
      rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity), one_mul]
      exact hrr
    calc
      3 * (R⁻¹ ^ 2 * ((R^m)⁻¹)^2) = (3 * (R⁻¹)^2) * ((R^m)⁻¹)^2 := by ring
      _ ≤ 1 * ((R^m)⁻¹)^2 := mul_le_mul_of_nonneg_right hbound (sq_nonneg _)
      _ = _ := one_mul _
  apply le_of_sq_le_sq _ (by positivity)
  calc
    ‖D u‖^2 ≤ ‖u‖^2 * ∑ k : Fin 3, ‖D (ket k)‖^2 :=
      squared_defect_le_columns (EuclideanSpace.basisFun (Fin 3) ℂ) D u
    _ ≤ 1 * (3 * ((R^(m+1))⁻¹)^2) :=
      mul_le_mul (by simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg _) hu 2)
        hsum (by positivity) zero_le_one
    _ ≤ _ := by simpa only [one_mul] using hbudget

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x} {J : ℝ}
variable {F : QG.ScalarModel.BH.Barrier} {B : QG.Canonical.BH.System w f J F}

/-- The actual ordinary and stopped inverses agree rapidly on every
occupied superposition once their three physical column comparisons do. -/
theorem occupied_stopped_of_column_bounds (A : QG.Canonical.BH.Occupation B)
    (hColumn : ∀ i (m : ℕ) (δ : ℝ), 0 < δ → ∀ᶠ R in atTop, ∀ h : A.first ≤ R,
      ∀ t ∈ Icc (QG.Canonical.BH.startTime B R)
        (max 120 (QG.Canonical.BH.sourceEnd B.pair i - δ)*R^3),
      t ≤ 120*R^3 → ∀ j : Fin 3,
        let v := (A.cols i R h).atTime t (ket j)
        ‖ordinary x v - f.stopped.symm v‖ ≤ (R^m)⁻¹) :
    ∀ i (m : ℕ) (δ : ℝ), 0 < δ → ∀ᶠ R in atTop, ∀ h : A.first ≤ R,
      ∀ t ∈ Icc (QG.Canonical.BH.startTime B R)
        (max 120 (QG.Canonical.BH.sourceEnd B.pair i - δ)*R^3),
      ∀ u : Letters.E, ‖u‖ ≤ 1 → t ≤ 120*R^3 →
        let v := (A.cols i R h).atTime t u
        ‖ordinary x v - f.stopped.symm v‖ ≤ (R^m)⁻¹ := by
  intro i m δ hδ
  filter_upwards [eventually_ge_atTop (2 : ℝ), hColumn i (m+1) δ hδ] with R hR hbound
  intro h t ht u hu htime
  let U := ((A.cols i R h).atTime t).toLinearMap
  let D := (x.J.symm.toLinearIsometry.toLinearMap - f.stopped.symm.toLinearIsometry.toLinearMap).comp U
  exact occupied_next_order D hR m (hbound h t ht htime) u hu

/-- The certified coefficient inner product gives an isometric linear
map in the stated section measure, even when the chosen pointwise reads
are only linear almost everywhere. -/
def coefficientIso {H : Hilbert} {α : Type} [MeasurableSpace α] {μ : Measure α}
    (P : QG.Canonical.ReleasedColumn.Coefficients (x := x) H α μ) :
    H.E →ₗᵢ[ℂ] Lp x.H.E 2 μ := by
  let read (v : H.E) := (P.square v).toLp (P.read v)
  have hInner (v u : H.E) : ⟪read v, read u⟫_ℂ = ⟪v, u⟫_ℂ := by
    rw [MeasureTheory.L2.inner_def, ← P.inner v u]
    apply integral_congr_ae
    filter_upwards [(P.square v).coeFn_toLp, (P.square u).coeFn_toLp] with a hv hu
    rw [hv, hu]
  let L : H.E →ₗ[ℂ] Lp x.H.E 2 μ :=
    { toFun := read
      map_add' := by
        intro v u
        apply sub_eq_zero.mp
        apply (inner_self_eq_zero (𝕜 := ℂ)).mp
        simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right, hInner]
        ring
      map_smul' := by
        intro z v
        change read (z • v) = z • read v
        apply sub_eq_zero.mp
        apply (inner_self_eq_zero (𝕜 := ℂ)).mp
        simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, hInner]
        ring }
  exact L.isometryOfInner hInner

/-- Extend all three actual return-chart errors from the canonical letters
using the linear return, the selected branch and the working cut. -/
theorem return_defects_of_columns {a : QG.Canonical.BH.Inputs B}
    {T : TerminalDecoder a} {R t : ℝ} (C : T.ReturnChart R t) (hR : 0 < R)
    (hLarge : 2 ≤ R) (U : Iso Letters x.H) (m : ℕ)
    (hColumns : ∀ k : Fin 3, QG.Scalar.Barriers.returnChartDefectBounds C hR (U (ket k)) (m+1)) :
    ∀ u : Letters.E, ‖u‖ ≤ 1 →
      QG.Scalar.Barriers.returnChartDefectBounds C hR (U u) m := by
  let P := a.released.placement R
  let stop := f.stopped.symm.toLinearIsometry.toLinearMap
  let returned := (T.decode R t).toLinearMap
  let launched := U.toLinearMap
  let live := (T.labels.P {l | l.2.2.2.2.2.1 = true}).toLinearMap.comp T.original.toLinearMap
  let forward := (a.released.whole R hR t true).toLinearMap.comp C.pre.toLinearMap
  let output := (coefficientIso P.output).toLinearMap.comp P.working.toLinearMap
  let D₁ := (forward.comp returned - output.comp stop).comp launched
  let D₂ := (returned - live.comp returned).comp launched
  let D₃ := (stop - P.working.toLinearMap.comp stop).comp launched
  intro u hu
  exact ⟨occupied_next_order D₁ hLarge m (fun k => (hColumns k).1) u hu,
    occupied_next_order D₂ hLarge m (fun k => (hColumns k).2.1) u hu,
    occupied_next_order D₃ hLarge m (fun k => (hColumns k).2.2) u hu⟩

/-- The return chart on both pulses is controlled on its whole occupied
unit ball through the stated preopening interval, with no change of chart. -/
theorem occupied_return_of_column_bounds {a : QG.Canonical.BH.Inputs B}
    (I : OnInputs a) (A : QG.Canonical.BH.Occupation B)
    (hColumns : ∀ i (m : ℕ) (δ : ℝ), 0 < δ → ∀ᶠ R in atTop, ∀ h : A.first ≤ R,
      ∀ t ∈ Icc (QG.Canonical.BH.startTime B R)
        (max 120 (QG.Canonical.BH.sourceEnd B.pair i - δ)*R^3),
      ∀ k : Fin 3, QG.Scalar.Barriers.returnChartDefectBounds (I.chart R t)
        (lt_of_lt_of_le (zero_lt_one.trans A.floor) h) ((A.cols i R h).atTime t (ket k)) m) :
    ∀ i (m : ℕ) (δ : ℝ), 0 < δ → ∀ᶠ R in atTop, ∀ h : A.first ≤ R,
      ∀ t ∈ Icc (QG.Canonical.BH.startTime B R)
        (max 120 (QG.Canonical.BH.sourceEnd B.pair i - δ)*R^3),
      ∀ u : Letters.E, ‖u‖ ≤ 1 →
        (I.chart R t).recovers (lt_of_lt_of_le (zero_lt_one.trans A.floor) h)
          ((A.cols i R h).atTime t u) m := by
  apply QG.Scalar.Barriers.occupiedRecovery_of_defect_bounds I A
  intro i m δ hδ
  filter_upwards [eventually_ge_atTop (2 : ℝ), hColumns i (m+1) δ hδ] with R hR hD
  intro h t ht
  exact return_defects_of_columns (I.chart R t) (lt_of_lt_of_le (zero_lt_one.trans A.floor) h)
    hR ((A.cols i R h).atTime t) m (hD h t ht)

end QG.Scalar.Binding
