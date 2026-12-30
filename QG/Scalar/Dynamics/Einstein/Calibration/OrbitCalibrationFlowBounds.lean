import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationFlow
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationLabelDerivative
import QG.Scalar.Geometry.Flow.CutCompact

/-! Growth along a signed calibration orbit. The zeroth-order
increment preserves a fixed fraction of the incident energy.
The inverse-moment estimate controls the label at low frequency. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields
open MeasureTheory Recognition Scattering Scattering.ParticleCalibration QG.Spectral
open scoped ComplexConjugate InnerProductSpace Classical ContDiff
open QG.Scalar.Geometry (xNorm_nonneg)
open QG.Scalar.Geometry.Dirichlet (x_sub xNorm_zero_eq_normAmp xNorm_sub_le_add amplitude_norm_of_order)
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

namespace OrbitBank.Flow

variable {S : OrbitBank} {c : Constants} {r : ℝ} {x : Amp} {y : ℝ → Amp}

local notation "I₂" => Ioo (-2:ℝ) 2
local notation "Ical" => uIcc 0 (-1:ℝ)

theorem inner_time {s : ℝ} (hs : s ∈ Ical) : s ∈ I₂ := by
  rw [uIcc_of_ge (by norm_num : (-1:ℝ) ≤ 0)] at hs
  exact ⟨lt_of_lt_of_le (by norm_num) hs.1,lt_of_le_of_lt hs.2 (by norm_num)⟩

theorem bounded_time {s : ℝ} (hs : s ∈ Ical) : |s| ≤ 1 := by
  simpa only [sub_zero,abs_neg,abs_one] using abs_sub_left_of_mem_uIcc hs

theorem speed_order (h : Flow S c r x y) (k : ℕ) (t : ℝ) :
    X k (S.field c (orbitPoint (h.valid t))) ∧
    xNorm k (S.field c (orbitPoint (h.valid t))) ≤
      growth c k * r * (xNorm k x * Real.exp (growth c k * r * |t|)) := by
  have hF := (field_order c k).choose_spec.2 S (h.valid t) (h.order t 2).1 (h.order t k).1
  exact ⟨hF.1,hF.2.trans (mul_le_mul
    (mul_le_mul_of_nonneg_left (h.cap t) (growth_nonneg c k)) (h.order t k).2
    (xNorm_nonneg _ _) (mul_nonneg (growth_nonneg c k) h.small.pos.le))⟩

theorem speed_inverse (h : Flow S c r x y) (t : ℝ) :
    Amplitude (weightAmp orbitInfraWeight (S.field c (orbitPoint (h.valid t)))) ∧
    normAmp (weightAmp orbitInfraWeight (S.field c (orbitPoint (h.valid t)))) ≤
      inverseGrowth c * r * (r + (r + normAmp (weightAmp orbitInfraWeight x)) *
        Real.exp (2 * inverseGrowth c * r * |t|)) := by
  have hF := (field_infrared c).choose_spec.2 S (h.valid t) (h.order t 2).1 (h.inverse t).1
  exact ⟨hF.1,hF.2.trans (mul_le_mul
    (mul_le_mul_of_nonneg_left (h.cap t) (inverseGrowth_nonneg c))
    (add_le_add (h.cap t) (h.inverse t).2) (add_nonneg (xNorm_nonneg _ _) (Real.sqrt_nonneg _))
    (mul_nonneg (inverseGrowth_nonneg c) h.small.pos.le))⟩

theorem increment (h : Flow S c r x y) {t : ℝ} (ht : t ∈ Ical) (k : ℕ) :
    xNorm k (y t - x) ≤ growth c k * r * Real.exp (growth c k * r) * xNorm k x := by
  let C := growth c k * r
  have hC : 0 ≤ C := mul_nonneg (growth_nonneg c k) h.small.pos.le
  let R := C * Real.exp C * xNorm k x
  have hR : 0 ≤ R := mul_nonneg (mul_nonneg hC (Real.exp_pos _).le) (xNorm_nonneg _ _)
  have hSeg : uIcc 0 t ⊆ Ical := uIcc_subset_uIcc left_mem_uIcc ht
  have hSpeed (u : ℝ) (hu : u ∈ uIcc 0 t) :
      OrbitControl (orbitOrder k) (S.speed c (orbitPoint (h.valid u))) R := by
    rw [S.speed_point c _ (S.field_valid c (h.valid u) (h.order u 2).1)]
    refine (orbit_control_order k _ hR).mpr ⟨(h.speed_order k u).1,(h.speed_order k u).2.trans ?_⟩
    have he := Real.exp_le_exp.mpr (mul_le_of_le_one_right hC (bounded_time (hSeg hu)))
    exact (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left he (xNorm_nonneg k x)) hC).trans_eq (by dsimp only [R,C]; ring)
  have hInc := orbit_control_increment (fun u hu => h.equation u (inner_time (hSeg hu))) hSpeed
  rw [← orbit_point_sub,sub_zero] at hInc
  have hD := ((orbit_control_order k _ (mul_nonneg hR (abs_nonneg _))).mp hInc).2
  rw [h.initial] at hD
  exact hD.trans (mul_le_of_le_one_right hR (bounded_time ht))

theorem lower (h : Flow S c r x y) {t : ℝ} (ht : t ∈ Ical) :
    xNorm 0 x / 2 ≤ xNorm 0 (y t) := by
  have hx := (h.order 0 0).1
  rw [h.initial] at hx
  have hD := xNorm_sub_le_add (h.order t 0).1 (x_sub (h.order t 0).1 hx)
  rw [sub_sub_cancel] at hD
  have hi := (h.increment ht 0).trans
    (mul_le_mul_of_nonneg_right h.small.loss (xNorm_nonneg 0 x))
  linarith only [hi,hD]

theorem inverse_limit (h : Flow S c r x y) {s : ℝ} (hs : s ∈ I₂) :
    Tendsto (fun t => normAmp (weightAmp orbitInfraWeight (y t - y s))) (𝓝 s) (𝓝 0) := by
  let K := inverseGrowth c * r
  let A := r + normAmp (weightAmp orbitInfraWeight x)
  let R := K * (r + A * Real.exp (2*K*2))
  have hr := h.small.pos.le
  have hK : 0 ≤ K := mul_nonneg (inverseGrowth_nonneg c) hr
  have hA : 0 ≤ A := add_nonneg hr (Real.sqrt_nonneg _)
  have hR : 0 ≤ R := by dsimp only [R]; positivity
  have hSpeed (u : ℝ) (hu : u ∈ I₂) :
      OrbitControl orbitInfraWeight (S.speed c (orbitPoint (h.valid u))) R := by
    rw [S.speed_point c _ (S.field_valid c (h.valid u) (h.order u 2).1)]
    refine (orbit_control_point orbit_infra_measurable _ hR).mpr
      ⟨(h.speed_inverse u).1,(h.speed_inverse u).2.trans ?_⟩
    rw [mul_assoc 2 (inverseGrowth c)]
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (abs_le.mpr ⟨hu.1.le,hu.2.le⟩) (by positivity))) hA)) hK
  have hLim : Tendsto (fun t => R * |t-s|) (𝓝 s) (𝓝 0) := by
    simpa only [id_eq,sub_self,abs_zero,mul_zero] using
      ((tendsto_id : Tendsto (fun t : ℝ => t) (𝓝 s) (𝓝 s)).sub_const s).abs.const_mul R
  refine squeeze_zero' (Eventually.of_forall fun _ => Real.sqrt_nonneg _) ?_ hLim
  filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht
  have hSeg : uIcc s t ⊆ I₂ := (ordConnected_Ioo).uIcc_subset hs ht
  have hI := orbit_control_increment (fun u hu => h.equation u (hSeg hu))
    (fun u hu => hSpeed u (hSeg hu))
  rw [← orbit_point_sub] at hI
  exact ((orbit_control_point orbit_infra_measurable _ (mul_nonneg hR (abs_nonneg _))).mp hI).2

end OrbitBank.Flow

end QG.Scalar.Dynamics.Einstein
