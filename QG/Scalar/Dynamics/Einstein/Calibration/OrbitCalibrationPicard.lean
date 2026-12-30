import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationPicardBounds
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.Order.ProjIcc

/-! Signed Picard evolution for a screen field that is Lipschitz on
the cap defined by the closed Fourier tests. -/

noncomputable section

open Filter MeasureTheory Set intervalIntegral
open scoped Topology NNReal

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

local notation "E" => (screenSpace : Type)
private abbrev PicardTime := Icc (-2 : ℝ) 2

/-- The signed Picard path stays in the cap and satisfies all the
weighted moment bounds, with a continuous extension to every time. -/
theorem orbit_control_picard (x : E) (F : E → E) (W₀ : Space3 → ℝ)
    {r K : ℝ} (hr : 0 < r) (hK : 0 ≤ K) (hSmall : 2 * K < 1)
    (W : ℕ → Space3 → ℝ) (A B : ℕ → ℝ)
    (hA : ∀ k, 0 ≤ A k) (hB : ∀ k, 0 ≤ B k)
    (hx : OrbitControl W₀ x (r / 2)) (hxMom : ∀ k, OrbitControl (W k) x (A k))
    (hLip : ∀ u v, OrbitControl W₀ u r → OrbitControl W₀ v r → ‖F u - F v‖ ≤ K * ‖u - v‖)
    (hCap : ∀ u, OrbitControl W₀ u r → OrbitControl W₀ (F u) (r / 4))
    (hMom : ∀ u, OrbitControl W₀ u r → ∀ k R, A k ≤ R →
      OrbitControl (W k) u R → OrbitControl (W k) (F u) (B k * R)) :
    ∃ y : ℝ → E, y 0 = x ∧ Continuous y ∧
      (∀ t ∈ Ioo (-2 : ℝ) 2, HasDerivAt y (F (y t)) t) ∧
      (∀ t, OrbitControl W₀ (y t) r) ∧
      (∀ t k, OrbitControl (W k) (y t) (A k * Real.exp (B k * |t|))) := by
  let p : ℝ → PicardTime := projIcc (-2) 2 (by norm_num)
  have hp : Continuous p := continuous_projIcc
  have hPAbs (t : ℝ) : |(p t : ℝ)| ≤ |t| := by
    by_cases hlo : t ≤ -2
    · have he := projIcc_of_le_left (a := (-2 : ℝ)) (b := 2) (by norm_num) hlo
      change |(projIcc (-2) 2 _ t : ℝ)| ≤ |t|
      rw [he, abs_of_nonpos (show t ≤ 0 by linarith)]
      norm_num
      linarith
    by_cases hhi : 2 ≤ t
    · have he := projIcc_of_right_le (a := (-2 : ℝ)) (b := 2) (by norm_num) hhi
      change |(projIcc (-2) 2 _ t : ℝ)| ≤ |t|
      rw [he, abs_of_nonneg (show 0 ≤ t by linarith)]
      norm_num
      exact hhi
    · have hmem : t ∈ Icc (-2 : ℝ) 2 := ⟨(lt_of_not_ge hlo).le, (lt_of_not_ge hhi).le⟩
      change |(projIcc (-2) 2 _ t : ℝ)| ≤ |t|
      rw [projIcc_of_mem _ hmem]
  let S : Set C(PicardTime, E) := {u |
    (∀ t, OrbitControl W₀ (u t) r) ∧
      ∀ t k, OrbitControl (W k) (u t) (A k * Real.exp (B k * |(t : ℝ)|))}
  have hS : IsClosed S := by
    have hEq : S =
        (⋂ t : PicardTime, {u : C(PicardTime, E) | OrbitControl W₀ (u t) r}) ∩
        (⋂ (t : PicardTime) (k : ℕ),
          {u : C(PicardTime, E) | OrbitControl (W k) (u t) (A k * Real.exp (B k * |(t : ℝ)|))}) := by
      ext u
      simp only [S, mem_ofPred_eq, mem_inter_iff, mem_iInter]
    rw [hEq]
    exact (isClosed_iInter fun t => (orbit_control_closed W₀ r).preimage (continuous_eval_const t)).inter
      (isClosed_iInter fun t => isClosed_iInter fun k =>
        (orbit_control_closed (W k) (A k * Real.exp (B k * |(t : ℝ)|))).preimage
          (continuous_eval_const t))
  have hExp (k : ℕ) (t : ℝ) : A k ≤ A k * Real.exp (B k * |t|) :=
    le_mul_of_one_le_right (hA k) (Real.one_le_exp (mul_nonneg (hB k) (abs_nonneg _)))
  let _ : Nonempty S := ⟨⟨ContinuousMap.const _ x,
    fun _ => orbit_control_mono hx (by linarith),
    fun t k => orbit_control_mono (hxMom k) (hExp k t)⟩⟩
  let _ : CompleteSpace S := hS.completeSpace_coe
  have hF : ContinuousOn F {u | OrbitControl W₀ u r} := by
    apply (LipschitzOnWith.of_dist_le_mul (K := ⟨K, hK⟩)
      (s := {u | OrbitControl W₀ u r}) ?_).continuousOn
    intro u hu v hv
    rw [dist_eq_norm, dist_eq_norm]
    exact hLip u v hu hv
  let field (u : S) (t : ℝ) := F (u.val (p t))
  have hc (u : S) : Continuous (field u) :=
    hF.comp_continuous (u.val.continuous.comp hp) (fun t => u.property.1 (p t))
  let step (u : S) : C(PicardTime, E) :=
    ⟨fun t => x + ∫ v in (0 : ℝ)..(t : ℝ), field u v,
      continuous_const.add ((continuous_primitive (fun a b => (hc u).intervalIntegrable a b) 0).comp
        continuous_subtype_val)⟩
  have hStep (u : S) : step u ∈ S := by
    have hBounds (t : PicardTime) := orbit_picard_integral_bounds hA hB hr.le hx hxMom (hc u)
      (fun s => hCap _ (u.property.1 (p s))) (fun s k => by
        have hMoment := hMom _ (u.property.1 (p s)) k _ (hExp k (p s)) (u.property.2 (p s) k)
        refine orbit_control_mono hMoment (mul_le_mul_of_nonneg_left ?_ (hB k))
        exact mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hPAbs s) (hB k))) (hA k))
      (abs_le.mpr t.property)
    exact ⟨fun t => (hBounds t).1, fun t => (hBounds t).2⟩
  let P (u : S) : S := ⟨step u, hStep u⟩
  let κ : ℝ≥0 := ⟨2 * K, by positivity⟩
  have hContract : ContractingWith κ P := by
    refine ⟨hSmall, LipschitzWith.of_dist_le_mul fun u v => ?_⟩
    change dist (step u) (step v) ≤ (2 * K) * dist u.val v.val
    refine (ContinuousMap.dist_le (show 0 ≤ (2 * K) * dist u.val v.val by positivity)).mpr fun t => ?_
    change dist (x + ∫ s in (0 : ℝ)..(t : ℝ), field u s)
      (x + ∫ s in (0 : ℝ)..(t : ℝ), field v s) ≤ _
    rw [dist_eq_norm]
    rw [add_sub_add_left_eq_sub, ← integral_sub ((hc u).intervalIntegrable _ _)
      ((hc v).intervalIntegrable _ _)]
    have hField (s : ℝ) : ‖field u s - field v s‖ ≤ K * dist u.val v.val := by
      apply (hLip _ _ (u.property.1 (p s)) (v.property.1 (p s))).trans
      apply mul_le_mul_of_nonneg_left _ hK
      rw [← dist_eq_norm]
      exact ContinuousMap.dist_apply_le_dist (p s)
    calc
      _ ≤ (K * dist u.val v.val) * |(t : ℝ) - 0| :=
        norm_integral_le_of_norm_le_const (fun s _ => hField s)
      _ ≤ (K * dist u.val v.val) * 2 := by
        rw [sub_zero]
        exact mul_le_mul_of_nonneg_left (abs_le.mpr t.property) (by positivity)
      _ = _ := by ring
  let u := ContractingWith.fixedPoint P hContract
  have hFixed : P u = u := hContract.fixedPoint_isFixedPt
  let y (t : ℝ) := u.val (p t)
  have hEq (t : ℝ) (ht : t ∈ Icc (-2 : ℝ) 2) :
      y t = x + ∫ s in (0 : ℝ)..t, field u s := by
    have hVal := congrArg (fun v : S => v.val (p t)) hFixed.symm
    change y t = x + ∫ s in (0 : ℝ)..(p t : ℝ), field u s at hVal
    simpa only [p, projIcc_of_mem _ ht] using hVal
  refine ⟨y, ?_, u.val.continuous.comp hp, ?_, fun t => u.property.1 (p t), ?_⟩
  · simpa only [integral_same, add_zero] using hEq 0 (by norm_num : (0 : ℝ) ∈ Icc (-2) 2)
  · intro t ht
    have hD := integral_hasDerivAt_right ((hc u).intervalIntegrable 0 t)
      (hc u).stronglyMeasurable.stronglyMeasurableAtFilter (hc u).continuousAt
    apply hD.const_add x |>.congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    exact hEq s (Ioo_subset_Icc_self hs)
  · intro t k
    exact orbit_control_mono (u.property.2 (p t) k)
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hPAbs t) (hB k))) (hA k))

end QG.Scalar.Dynamics.Einstein
