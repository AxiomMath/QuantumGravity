import QG.Scalar.Measurements.NullFaces.Flux.SeedLowEnergyRead

/-! The scalar skew pairing under one literal weighted low read. -/

noncomputable section

open Filter MeasureTheory Set
open QG.ScalarModel.Null (Dlow)
open scoped ContDiff Interval Topology

namespace QG.Scalar.Laboratory

set_option autoImplicit false
set_option maxHeartbeats 1400000

def stationFluxLowSkew (y z : ℝ → ℝ) (r : ℝ) : ℝ :=
  y r * deriv z r - deriv y r * z r

private theorem stationFluxLow_eqOn_skew {R : ℝ} {y z Y Z : ℝ → ℝ}
    (hy : EqOn y Y (Ioc 0 R)) (hz : EqOn z Z (Ioc 0 R)) :
    EqOn (stationFluxLowSkew y z) (stationFluxLowSkew Y Z) (Ioo 0 R) := by
  intro r hr
  have hy' : y =ᶠ[𝓝 r] Y := Filter.mem_of_superset (isOpen_Ioo.mem_nhds hr) fun _ ht => hy (Ioo_subset_Ioc_self ht)
  have hz' : z =ᶠ[𝓝 r] Z := Filter.mem_of_superset (isOpen_Ioo.mem_nhds hr) fun _ ht => hz (Ioo_subset_Ioc_self ht)
  simp only [stationFluxLowSkew,hy'.eq_of_nhds,hz'.eq_of_nhds,hy'.deriv_eq,hz'.deriv_eq]

private theorem stationFluxLow_skew_continuous {R : ℝ} {y z : ℝ → ℝ}
    (hy : ∀ r ∈ Icc 0 R, ContDiffAt ℝ 2 y r)
    (hz : ∀ r ∈ Icc 0 R, ContDiffAt ℝ 2 z r) :
    ContinuousOn (stationFluxLowSkew y z) (Icc 0 R) := by
  have h (f : ℝ → ℝ) (hf : ∀ r ∈ Icc 0 R, ContDiffAt ℝ 2 f r) :
      ContinuousOn f (Icc 0 R) ∧ ContinuousOn (deriv f) (Icc 0 R) :=
    ⟨fun r hr => (hf r hr).continuousAt.continuousWithinAt,
      fun r hr => ((hf r hr).derivWithin (m := 0) (by simp)).continuousAt.continuousWithinAt⟩
  exact ((h y hy).1.mul (h z hz).2).sub ((h y hy).2.mul (h z hz).1)

private theorem stationFluxLow_skew_integrable {R : ℝ} {y z Y Z : ℝ → ℝ}
    (hy : EqOn y Y (Ioc 0 R)) (hz : EqOn z Z (Ioc 0 R))
    (hY : ∀ r ∈ Icc 0 R, ContDiffAt ℝ 2 Y r)
    (hZ : ∀ r ∈ Icc 0 R, ContDiffAt ℝ 2 Z r) :
    IntegrableOn (stationFluxLowSkew y z) (Ioc 0 R) := by
  rw [integrableOn_Ioc_iff_integrableOn_Ioo]
  exact (((stationFluxLow_skew_continuous hY hZ).integrableOn_compact isCompact_Icc).mono_set
    Ioo_subset_Icc_self).congr_fun (stationFluxLow_eqOn_skew hy hz).symm measurableSet_Ioo

private theorem stationFluxLow_regular_rep {R : ℝ} (hR : 0 < R) (p : ℕ)
    {U f y Y : ℝ → ℝ}
    (hU : ∀ r ∈ Icc 0 R, ∀ m : ℕ, ContDiffAt ℝ m U r)
    (hUne : ∀ r ∈ Icc 0 R, U r ≠ 0)
    (hWeight : EqOn f (fun r => r^p * U r) (Ioc 0 R))
    (hYeq : EqOn y Y (Ioc 0 R)) (hY : ∀ r ∈ Icc 0 R, ∀ m : ℕ, ContDiffAt ℝ m Y r) :
    ∃ X : ℝ → ℝ, X 0 = Y 0 ∧ EqOn (Dlow f y) X (Ioc 0 R) ∧
      ∀ r ∈ Icc 0 R, ∀ m : ℕ, ContDiffAt ℝ m X r := by
  have hYd : ContinuousOn (deriv Y) (Icc 0 R) := fun r hr =>
    ((hY r hr 2).derivWithin (m := 0) (by simp)).continuousAt.continuousWithinAt
  obtain ⟨L,hL,hBound⟩ := seedEvenEnergy_compact_bound isCompact_Icc hYd
  obtain ⟨_,_,hRep⟩ := seedLowEnergy_factoredRead hR p hU hUne
  obtain ⟨X,hX0,hXeq,hX,_⟩ := hRep (zero_le_one.trans hL) hWeight hYeq hY hBound
  exact ⟨X,hX0,hXeq,hX⟩

private theorem stationFluxLow_once_deriv {R : ℝ} {f W y Y X : ℝ → ℝ}
    (hWeight : EqOn f W (Ioc 0 R))
    (hW : ∀ r ∈ Icc 0 R, ContDiffAt ℝ 1 W r)
    (hWne : ∀ r ∈ Ioc 0 R, W r ≠ 0)
    (hy : EqOn y Y (Ioc 0 R)) (hY : ∀ r ∈ Icc 0 R, ContDiffAt ℝ 2 Y r)
    (hX : EqOn (Dlow f y) X (Ioc 0 R)) {r : ℝ} (hr : r ∈ Ioo 0 R) :
    HasDerivAt X (-deriv Y r + deriv W r / W r * (Y r - X r)) r := by
  let N (s : ℝ) := 2 * ∫ t in (0 : ℝ)..s, W t * deriv Y t
  have hA (s : ℝ) (hs : s ∈ Ioc 0 R) : X s = Y s - N s / W s := by
    have hEq : (∫ t in (0 : ℝ)..s, f t * deriv y t) = ∫ t in (0 : ℝ)..s, W t * deriv Y t := by
      apply intervalIntegral.integral_congr_Ioo_of_le hs.1.le
      intro t ht
      have hNear : y =ᶠ[𝓝 t] Y := Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht) fun a ha =>
        hy ⟨ha.1,ha.2.le.trans hs.2⟩
      change f t * deriv y t = W t * deriv Y t
      rw [hWeight ⟨ht.1,ht.2.le.trans hs.2⟩, hNear.deriv_eq]
    rw [← hX hs, Dlow, hy hs, hWeight hs,hEq]
    dsimp only [N]
    ring
  have hInt : ContinuousOn (fun t => W t * deriv Y t) (Icc 0 R) :=
    (show ContinuousOn W (Icc 0 R) from fun t ht => (hW t ht).continuousAt.continuousWithinAt).mul
      (fun t ht => ((hY t ht).derivWithin (m := 0) (by simp)).continuousAt.continuousWithinAt)
  have hN : HasDerivAt N (2 * (W r * deriv Y r)) r :=
    (intervalIntegral.integral_hasDerivAt_right
      ((hInt.mono (Icc_subset_Icc_right hr.2.le)).intervalIntegrable_of_Icc hr.1.le)
      ((hInt.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo r hr)
      (hInt.continuousAt (Icc_mem_nhds hr.1 hr.2))).const_mul 2
  have hYd := (hY r (Ioo_subset_Icc_self hr)).differentiableAt (by norm_num)
  have hWd := (hW r (Ioo_subset_Icc_self hr)).differentiableAt_one
  have hw := hWne r (Ioo_subset_Ioc_self hr)
  have hD := hYd.hasDerivAt.fun_sub (hN.fun_div hWd.hasDerivAt hw)
  refine (hD.congr_of_eventuallyEq (Filter.mem_of_superset (isOpen_Ioo.mem_nhds hr)
    fun s hs => hA s (Ioo_subset_Ioc_self hs))).congr_deriv ?_
  rw [hA r (Ioo_subset_Ioc_self hr)]
  field_simp [hw]
  ring

private theorem stationFluxLow_single_integral {R : ℝ} (hR : 0 < R)
    {f W y z Y Z X V : ℝ → ℝ}
    (hWeight : EqOn f W (Ioc 0 R))
    (hW : ∀ r ∈ Icc 0 R, ContDiffAt ℝ 1 W r)
    (hWne : ∀ r ∈ Ioc 0 R, W r ≠ 0)
    (hy : EqOn y Y (Ioc 0 R)) (hz : EqOn z Z (Ioc 0 R))
    (hY : ∀ r ∈ Icc 0 R, ContDiffAt ℝ 2 Y r)
    (hZ : ∀ r ∈ Icc 0 R, ContDiffAt ℝ 2 Z r)
    (hXeq : EqOn (Dlow f y) X (Ioc 0 R)) (hVeq : EqOn (Dlow f z) V (Ioc 0 R))
    (hX : ∀ r ∈ Icc 0 R, ContDiffAt ℝ 2 X r)
    (hV : ∀ r ∈ Icc 0 R, ContDiffAt ℝ 2 V r)
    (hX0 : X 0 = Y 0) (hV0 : V 0 = Z 0) :
    (∫ r in Ioc 0 R, stationFluxLowSkew y z r) -
      (∫ r in Ioc 0 R, stationFluxLowSkew (Dlow f y) (Dlow f z) r) =
        Dlow f y R * z R - y R * Dlow f z R := by
  let p (r : ℝ) := X r * Z r - Y r * V r
  have hP (r : ℝ) (hr : r ∈ Icc 0 R) : ContDiffAt ℝ 1 p r := by
    exact (((hX r hr).of_le (by norm_num)).mul ((hZ r hr).of_le (by norm_num))).sub
      (((hY r hr).of_le (by norm_num)).mul ((hV r hr).of_le (by norm_num)))
  have hDer (r : ℝ) (hr : r ∈ Ioo 0 R) :
      HasDerivAt p (stationFluxLowSkew Y Z r - stationFluxLowSkew X V r) r := by
    have hX' := stationFluxLow_once_deriv hWeight hW hWne hy hY hXeq hr
    have hV' := stationFluxLow_once_deriv hWeight hW hWne hz hZ hVeq hr
    have hY' := ((hY r (Ioo_subset_Icc_self hr)).differentiableAt (by norm_num)).hasDerivAt
    have hZ' := ((hZ r (Ioo_subset_Icc_self hr)).differentiableAt (by norm_num)).hasDerivAt
    refine ((hX'.fun_mul hZ').fun_sub (hY'.fun_mul hV')).congr_deriv ?_
    rw [stationFluxLowSkew, stationFluxLowSkew, hX'.deriv,hV'.deriv]
    ring
  have hS := stationFluxLow_skew_continuous hY hZ
  have hT := stationFluxLow_skew_continuous hX hV
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR.le
    (fun r hr => (hP r hr).continuousAt.continuousWithinAt) hDer
    ((hS.sub hT).intervalIntegrable_of_Icc hR.le)
  rw [intervalIntegral.integral_sub (hS.intervalIntegrable_of_Icc hR.le)
    (hT.intervalIntegrable_of_Icc hR.le)] at hFTC
  rw [intervalIntegral.integral_of_le hR.le, intervalIntegral.integral_of_le hR.le] at hFTC
  have hr : R ∈ Ioc 0 R := ⟨hR,le_rfl⟩
  have hEq (a b A B : ℝ → ℝ) (ha : EqOn a A (Ioc 0 R)) (hb : EqOn b B (Ioc 0 R)) :
      (∫ r in Ioc 0 R, stationFluxLowSkew a b r) =
        ∫ r in Ioc 0 R, stationFluxLowSkew A B r := by
    rw [integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo (stationFluxLow_eqOn_skew ha hb)
  rw [hEq _ _ _ _ hy hz, hEq _ _ _ _ hXeq hVeq, hFTC]
  simp only [p,hX0,hV0,sub_self, sub_zero,hy hr,hz hr,hXeq hr,hVeq hr]

end QG.Scalar.Laboratory
