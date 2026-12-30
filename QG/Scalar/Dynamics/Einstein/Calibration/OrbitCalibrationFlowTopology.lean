import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationFlowBounds

/-! Strong continuity of the installed velocity in the energy
scale and the inverse moment. Only the latter uses a bank-dependent
constant. This gives the full physical label derivative. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields
open MeasureTheory Recognition Scattering Scattering.ParticleCalibration QG.Spectral
open scoped ComplexConjugate InnerProductSpace Classical ContDiff
open QG.Scalar.Geometry (xNorm_nonneg)
open QG.Scalar.Geometry.Dirichlet (x_sub xNorm_zero_eq_normAmp xNorm_sub_le_add amplitude_norm_of_order)
open QG.Scalar.Geometry.Dirichlet (xNorm_split_bound)
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

namespace OrbitBank.Flow

variable {S : OrbitBank} {c : Constants} {r : ℝ} {x : Amp} {y : ℝ → Amp}

local notation "I₂" => Ioo (-2:ℝ) 2
local notation "Ical" => uIcc 0 (-1:ℝ)

def drift (h : Flow S c r x y) (t : ℝ) : Amp :=
  S.field c (orbitPoint (h.valid t))

theorem drift_valid (h : Flow S c r x y) (t : ℝ) : Amplitude (h.drift t) :=
  S.field_valid c (h.valid t) (h.order t 2).1

theorem drift_moments (h : Flow S c r x y) (m : ℕ) (t : ℝ) :
    X m (h.drift t) ∧ Amplitude (weightAmp orbitInfraWeight (h.drift t)) :=
  ⟨(h.speed_order m t).1,(h.speed_inverse t).1⟩

theorem energy_limit (h : Flow S c r x y) (s : ℝ) :
    Tendsto (fun t => normAmp (y t - y s)) (𝓝 s) (𝓝 0) := by
  have hL := tendsto_iff_norm_sub_tendsto_zero.mp (h.continuous.tendsto s)
  simpa only [← orbit_point_sub,orbit_point_norm] using hL

theorem drift_order_limit (h : Flow S c r x y) (m : ℕ) (s : ℝ) :
    Tendsto (fun t => xNorm m (h.drift t - h.drift s)) (𝓝 s) (𝓝 0) := by
  obtain ⟨C,_,hC⟩ := field_lipschitz c
  have hBase : Tendsto (fun t => normAmp (h.drift t - h.drift s)) (𝓝 s) (𝓝 0) := by
    have hL := (h.energy_limit s).const_mul (C*r)
    rw [mul_zero] at hL
    exact squeeze_zero (fun _ => Real.sqrt_nonneg _) (fun t =>
      hC S (h.valid t) (h.valid s) (h.order t 2).1 (h.order s 2).1 (h.cap t) (h.cap s)) hL
  let P (t : ℝ) := growth c (m+1) * r *
    (xNorm (m+1) x * Real.exp (growth c (m+1) * r * |t|))
  have hP : Continuous P := by unfold P; fun_prop
  have hTest (t : ℝ) : xNorm (m+1) (h.drift t - h.drift s) ≤ P t + P s :=
    (xNorm_sub_le_add (h.drift_moments (m+1) t).1 (h.drift_moments (m+1) s).1).trans
      (add_le_add (h.speed_order (m+1) t).2 (h.speed_order (m+1) s).2)
  have hNN := (xNorm_nonneg _ _).trans (hTest s)
  apply tendsto_order.2
  refine ⟨fun _ ha => .of_forall fun _ => ha.trans_le (xNorm_nonneg _ _),?_⟩
  intro ε hε
  let A := 1 + (P s + P s) / ε
  have hA : 0 < A := add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg hNN hε.le)
  have hTail : A ^ m * 0 + A⁻¹ * (P s + P s) < ε := by
    rw [mul_zero,zero_add,← div_eq_inv_mul,div_lt_iff₀ hA]
    dsimp only [A]
    rw [mul_add,mul_one,mul_div_cancel₀ _ hε.ne']
    exact lt_add_of_pos_left _ hε
  have hL := (hBase.const_mul (A^m)).add (((hP.tendsto s).add_const (P s)).const_mul A⁻¹)
  filter_upwards [hL.eventually_lt_const hTail] with t ht
  exact (xNorm_split_bound hA (x_sub (h.drift_moments (m+1) t).1
    (h.drift_moments (m+1) s).1)).trans_lt ((add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (hTest t) (inv_nonneg.mpr hA.le))).trans_lt ht)

theorem drift_inverse_limit (h : Flow S c r x y) {s : ℝ} (hs : s ∈ I₂) :
    Tendsto (fun t => normAmp (weightAmp orbitInfraWeight (h.drift t - h.drift s)))
      (𝓝 s) (𝓝 0) := by
  obtain ⟨C,hC,hGap⟩ := field_infrared_gap c S
  let P (t : ℝ) := (r + normAmp (weightAmp orbitInfraWeight x)) *
    Real.exp (2 * inverseGrowth c * r * |t|)
  have hP : Continuous P := by unfold P; fun_prop
  have hL := (tendsto_const_nhds (x := C) |>.mul
    (tendsto_const_nhds (x := r+r) |>.add ((hP.tendsto s).add_const (P s)))).mul
      ((h.energy_limit s).add (h.inverse_limit hs))
  rw [add_zero,mul_zero] at hL
  refine squeeze_zero (fun _ => Real.sqrt_nonneg _) (fun t => ?_) hL
  have hCap (u : ℝ) := (amplitude_norm_of_order (h.order u 2).1).2.trans (h.cap u)
  exact (hGap (h.valid t) (h.valid s) (h.inverse t).1 (h.inverse s).1).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add (hCap t) (hCap s))
        (add_le_add (h.inverse t).2 (h.inverse s).2)) hC)
      (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))

theorem label_derivative (h : Flow S c r x y) (m : ℕ) {s : ℝ} (hs : s ∈ I₂) :
    HasDerivAt (fun t => ampLp (toAmp c (y t))) (ampLp (toAmp c (h.drift s))) s ∧
    HasDerivAt (fun t => ampLp (weightAmp (labelWeight m) (toAmp c (y t))))
      (ampLp (weightAmp (labelWeight m) (toAmp c (h.drift s)))) s := by
  refine orbit_label_derivative c m h.valid h.drift_valid
    (fun t => ⟨(h.order t m).1,(h.inverse t).1⟩) (h.drift_moments m)
    (h.drift_order_limit m s) (h.drift_inverse_limit hs) ?_
  filter_upwards [isOpen_Ioo.mem_nhds hs] with u hu
  exact h.equation u hu

end OrbitBank.Flow

end QG.Scalar.Dynamics.Einstein
