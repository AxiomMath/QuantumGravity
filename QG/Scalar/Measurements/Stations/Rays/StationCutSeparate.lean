import QG.Scalar.Measurements.Stations.Rays.StationCutSpace
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-! The field and momentum coordinates separate completed radial cuts. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff InnerProductSpace Interval

namespace QG.Scalar.Measurements.Stations

open private stationCut_memLp_of_continuousOn stationCut_inner
  from QG.Scalar.Measurements.Stations.Rays.StationCutMode
open private regularCuts from QG.Scalar.Measurements.Stations.Rays.StationCutSpace

set_option autoImplicit false

theorem stationCutL2_separate {b : ℝ} {u : StationCutL2 b}
    (h : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioo 0 b →
       (∫ x in Ioo (0:ℝ) b, φ x * u x) = 0) : u = 0 := by
  have hloc := ((Lp.memLp u).locallyIntegrable (by norm_num)).locallyIntegrableOn (Ioo 0 b)
  have hzero := isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc
    (fun φ hφ hcompact hs => by simpa only [smul_eq_mul] using h φ hφ hcompact hs)
  apply Lp.ext
  filter_upwards [hzero, ae_restrict_mem measurableSet_Ioo,
    Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo 0 b))] with x hz hx h0
  exact (hz hx).trans h0.symm

private theorem completedCutTest {b : ℝ} (hb : 0 < b) (n : ℕ) {X : StationCutMode b}
    (hX : X ∈ stationCutSpace b hb n) (hf : X 0 = 0) (i : Fin 4) {u v : ℝ → ℝ}
    (hu : MemLp u 2 (volume.restrict (Ioo 0 b))) (hv : MemLp v 2 (volume.restrict (Ioo 0 b)))
    (h : ∀ f p : ℝ → ℝ, StationCutRegular b f p →
      ⟪hu.toLp u, stationCutMode b n f p i⟫_ℝ =
        ⟪hv.toLp v, stationCutMode b n f p 0⟫_ℝ) :
    (∫ x in Ioo (0:ℝ) b, u x * X i x) = 0 := by
  have hEval (j : Fin 4) : Continuous (fun Y : StationCutMode b => Y j) :=
    PiLp.continuous_apply 2 (fun _ : Fin 4 => StationCutL2 b) j
  have hEq : Set.EqOn (fun Y : StationCutMode b => ⟪hu.toLp u, Y i⟫_ℝ)
      (fun Y => ⟪hv.toLp v, Y 0⟫_ℝ) (regularCuts b hb n : Set (StationCutMode b)) := by
    rintro Y ⟨f, p, hReg, rfl⟩
    exact h f p hReg
  have hClosure : X ∈ closure (regularCuts b hb n : Set (StationCutMode b)) := hX
  have hp := hEq.closure (continuous_const.inner (hEval i))
    (continuous_const.inner (hEval 0)) hClosure
  change ⟪hu.toLp u, X i⟫_ℝ = ⟪hv.toLp v, X 0⟫_ℝ at hp
  rw [hf, inner_zero_right,
    stationCut_inner hu.coeFn_toLp Filter.EventuallyEq.rfl] at hp
  exact hp

private theorem completedCut_derivative_zero {b : ℝ} (hb : 0 < b) (n : ℕ)
    {X : StationCutMode b} (hX : X ∈ stationCutSpace b hb n) (hf : X 0 = 0) : X 2 = 0 := by
  apply stationCutL2_separate
  intro φ hφ _ hSupport
  have hφ' := hφ.continuous_deriv (by simp)
  have hφ0 : φ 0 = 0 :=
    image_eq_zero_of_notMem_tsupport (fun hx => (lt_irrefl 0) (hSupport hx).1)
  have hφb : φ b = 0 :=
    image_eq_zero_of_notMem_tsupport (fun hx => (lt_irrefl b) (hSupport hx).2)
  have hTest := stationCut_memLp_of_continuousOn hb hφ.continuous.continuousOn
  have hTestDeriv : MemLp (fun x => -b * deriv φ x) 2 (volume.restrict (Ioo 0 b)) :=
    stationCut_memLp_of_continuousOn hb ((continuous_const (y := -b)).mul hφ').continuousOn
  refine completedCutTest hb n hX hf 2 hTest hTestDeriv ?_
  intro f p hReg
  obtain ⟨hValue, _, hDeriv, _⟩ := stationCutMode_ae hb n hReg
  rw [stationCut_inner hTest.coeFn_toLp hDeriv, stationCut_inner hTestDeriv.coeFn_toLp hValue]
  have hf' : ContinuousOn (deriv f) (Icc 0 b) := fun x hx =>
    ((hReg.1 x hx).derivWithin (m := 0) (by simp)).continuousAt.continuousWithinAt
  have hParts := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := φ) (v := f) (u' := deriv φ) (v' := deriv f)
    (fun x _ => (hφ.differentiable (by simp) x).hasDerivAt)
    (fun x hx => (hReg.1 x (uIcc_of_le hb.le ▸ hx)).differentiableAt_one.hasDerivAt)
    (hφ'.continuousOn.intervalIntegrable_of_Icc hb.le) (hf'.intervalIntegrable_of_Icc hb.le)
  calc
    _ = -(∫ x in Ioo (0:ℝ) b, deriv φ x * f x) := by
      simpa only [intervalIntegral.integral_of_le hb.le, integral_Ioc_eq_integral_Ioo,
        hφ0, hφb, zero_mul, sub_self, zero_sub] using hParts
    _ = _ := by
      rw [← integral_neg]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x => by
        change -(deriv φ x * f x) = (-b * deriv φ x) * (f x / b)
        field_simp [hb.ne']

private theorem completedCut_angular_zero {b : ℝ} (hb : 0 < b) (n : ℕ)
    {X : StationCutMode b} (hX : X ∈ stationCutSpace b hb n) (hf : X 0 = 0) : X 3 = 0 := by
  let k := Real.sqrt ((n:ℝ)*(n+1))
  have hWeighted (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) :
      (∫ x in Ioo (0:ℝ) b, (x * φ x) * X 3 x) = 0 := by
    have hTest : MemLp (fun x => x * φ x) 2 (volume.restrict (Ioo 0 b)) :=
      stationCut_memLp_of_continuousOn hb (continuous_id.mul hφ.continuous).continuousOn
    have hTestValue : MemLp (fun x => b * k * φ x) 2 (volume.restrict (Ioo 0 b)) :=
      stationCut_memLp_of_continuousOn hb ((continuous_const (y := b * k)).mul hφ.continuous).continuousOn
    refine completedCutTest hb n hX hf 3 hTest hTestValue ?_
    intro f p hReg
    obtain ⟨hValue, _, _, hAngular⟩ := stationCutMode_ae hb n hReg
    rw [stationCut_inner hTest.coeFn_toLp hAngular, stationCut_inner hTestValue.coeFn_toLp hValue]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    change (x * φ x) * (k * (f x / x)) = (b * k * φ x) * (f x / b)
    field_simp [hb.ne', hx.1.ne']
  have hMem : MemLp (fun x => x * X 3 x) 2 (volume.restrict (Ioo 0 b)) := by
    refine (Lp.memLp (X 3)).of_le_mul (c := b)
      (continuous_id.aestronglyMeasurable.mul (Lp.aestronglyMeasurable (X 3))) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    rw [norm_mul, Real.norm_of_nonneg hx.1.le]
    exact mul_le_mul_of_nonneg_right hx.2.le (norm_nonneg _)
  have hZero : hMem.toLp (fun x => x * X 3 x) = 0 := by
    apply stationCutL2_separate
    intro φ hφ _ _
    calc
      _ = ∫ x in Ioo (0:ℝ) b, (x * φ x) * X 3 x := by
        apply integral_congr_ae
        filter_upwards [hMem.coeFn_toLp] with x hx
        rw [hx]
        ring
      _ = 0 := hWeighted φ hφ
  have hWeightedZero := hMem.coeFn_toLp
  rw [hZero] at hWeightedZero
  apply Lp.ext
  filter_upwards [hWeightedZero, ae_restrict_mem measurableSet_Ioo,
    Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo 0 b))] with x hWeight hx h0
  exact ((mul_eq_zero.mp (hWeight.symm.trans h0)).resolve_left hx.1.ne').trans h0.symm

theorem stationCutSeparate {b : ℝ} (hb : 0 < b) (n : ℕ) {X : StationCutMode b}
    (hX : X ∈ stationCutSpace b hb n) (hf : X 0 = 0) (hp : X 1 = 0) : X = 0 := by
  apply PiLp.ext
  intro i
  fin_cases i
  · exact hf
  · exact hp
  · exact completedCut_derivative_zero hb n hX hf
  · exact completedCut_angular_zero hb n hX hf

end QG.Scalar.Measurements.Stations
