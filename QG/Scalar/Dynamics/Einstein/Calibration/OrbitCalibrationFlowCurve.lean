import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationFlowTopology

/-! The displacement centre has a continuous extension in amplitude.
Keep the original path on an open neighborhood of the signed segment,
so that both endpoints have two-sided derivatives. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields
open MeasureTheory Recognition Scattering Scattering.ParticleCalibration QG.Spectral
open scoped ComplexConjugate InnerProductSpace Classical ContDiff
open Radiation
open private weightAmp_real_smul ampLp_real_smul from QG.Scalar.Fields.Operators.MarkedMovingDisplacement
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

namespace OrbitBank.Flow

variable {S : OrbitBank} {c : Constants} {r : ℝ} {x : Amp} {y : ℝ → Amp}

local notation "I₂" => Ioo (-2:ℝ) 2
local notation "Ical" => uIcc 0 (-1:ℝ)

private def hold (t : ℝ) : ℝ :=
  projIcc (-3/2) (3/2) (by norm_num) t

private theorem hold_range (t : ℝ) : hold t ∈ I₂ := by
  have h := (projIcc (-3/2) (3/2) (by norm_num) t).property
  exact ⟨lt_of_lt_of_le (by norm_num) h.1,lt_of_le_of_lt h.2 (by norm_num)⟩

private theorem hold_near {s : ℝ} (hs : s ∈ Ical) :
    ∀ᶠ t in 𝓝 s, hold t = t := by
  have h := abs_le.mp (bounded_time hs)
  have hs' : s ∈ Ioo (-3/2:ℝ) (3/2) :=
    ⟨lt_of_lt_of_le (by norm_num) h.1,lt_of_le_of_lt h.2 (by norm_num)⟩
  filter_upwards [isOpen_Ioo.mem_nhds hs'] with t ht
  exact congrArg Subtype.val (projIcc_of_mem (by norm_num) (Ioo_subset_Icc_self ht))

def path (y : ℝ → Amp) (s : ℝ) : Amp := y (hold s)

theorem path_eq (y : ℝ → Amp) {s : ℝ} (hs : s ∈ Ical) : path y s = y s :=
  congrArg y (hold_near hs).self_of_nhds

theorem curve (h : Flow S c r x y) : OrbitCalibrationCurve c Ical (path y) := by
  have hC : Continuous hold := continuous_subtype_val.comp continuous_projIcc
  have hD (m : ℕ) (s : ℝ) := h.label_derivative m (hold_range s)
  have hValid (s : ℝ) (m : ℕ) :=
    orbit_label_moments_of_energy c m (h.order (hold s) m).1 (h.inverse (hold s)).1
  refine ⟨fun s => (hValid s 0).1,fun s m => (hValid s m).2.1,continuous_iff_continuousAt.mpr
    (fun s => ?_),fun m s _ => ContinuousAt.continuousWithinAt ?_,
    fun s => ⟨(h.order _ 2).1,(h.cap _).trans h.small.unit⟩⟩
  · exact (hD 0 s).1.continuousAt.comp (hC.continuousAt (x := s))
  · exact (hD m s).2.continuousAt.comp (hC.continuousAt (x := s))

def gradient (h : Flow S c r x y) (s : ℝ) : Amp := S.label c (orbitPoint (h.valid s))

theorem velocity_eq (h : Flow S c r x y) (s : ℝ) :
    ((-1/c.hbar:ℝ)*S.L) • h.gradient s = S.L • toAmp c (h.drift s) := by
  rw [gradient,drift,S.field_label,smul_smul,mul_comm S.L]

theorem velocity (h : Flow S c r x y) :
    ContinuousOn (fun s => ampLp (((-1/c.hbar:ℝ)*S.L) • h.gradient s)) Ical := by
  have hV (t : ℝ) :=
    (orbit_label_moments_of_energy c 1 (h.drift_moments 1 t).1 (h.drift_moments 1 t).2).1
  simp_rw [h.velocity_eq,fun t => ampLp_real_smul (hV t) S.L]
  intro s hs
  have hCont := (orbit_label_continuousAt c 1 (h.drift_moments 1)
    (h.drift_order_limit 1 s) (h.drift_inverse_limit (inner_time hs))).1
  exact (hCont.const_smul S.L).continuousWithinAt

theorem displacement_derivative (h : Flow S c r x y) {s : ℝ} (hs : s ∈ Ical) :
    HasDerivAt (fun t => ampLp (broadLabel c S.L (path y) t))
      (ampLp (((-1/c.hbar:ℝ)*S.L) • h.gradient s)) s := by
  have hV :=
    (orbit_label_moments_of_energy c 1 (h.drift_moments 1 s).1 (h.drift_moments 1 s).2).1
  rw [h.velocity_eq,ampLp_real_smul hV]
  apply ((h.label_derivative 1 (inner_time hs)).1.const_smul S.L).congr_of_eventuallyEq
  filter_upwards [hold_near hs] with t ht
  rw [broadLabel,ampLp_real_smul (h.curve.valid t),path,ht]
  rfl

theorem displacement_moment (h : Flow S c r x y) {s : ℝ} (hs : s ∈ Ical) :
    HasDerivAt (fun t => ampLp (weightAmp (labelWeight 1)
      (broadLabel c S.L (path y) t - broadLabel c S.L (path y) s)))
      (ampLp (weightAmp (labelWeight 1) (((-1/c.hbar:ℝ)*S.L) • h.gradient s))) s := by
  have hV :=
    (orbit_label_moments_of_energy c 1 (h.drift_moments 1 s).1 (h.drift_moments 1 s).2).2.1
  rw [h.velocity_eq,weightAmp_real_smul,ampLp_real_smul hV]
  let f t := weightAmp (labelWeight 1) (toAmp c (path y t))
  have hf (t : ℝ) : Amplitude (f t) := h.curve.weighted t 1
  have hD := ((h.label_derivative 1 (inner_time hs)).2.const_smul S.L).sub_const (S.L • ampLp (f s))
  apply hD.congr_of_eventuallyEq
  filter_upwards [hold_near hs] with t ht
  rw [weightAmp_sub,broadLabel,broadLabel,weightAmp_real_smul,weightAmp_real_smul,
    ampLp_sub (Fields.line_valid (hf t) _) (Fields.line_valid (hf s) _),
    ampLp_real_smul (hf t),ampLp_real_smul (hf s)]
  dsimp only [f,path]
  rw [ht]
  rfl

theorem motion (h : Flow S c r x y) :
    OrbitCalibrationMotion c S.L (orbitCalibrationHamiltonian S.windows S.first S.colour
      (einsteinTable c S.widths S.width_pos) S.L) (path y) h.gradient := by
  refine ⟨fun s _ => S.label_valid c (h.valid s) (h.order s 2).1,
    fun s _ k => S.label_weighted c (h.valid s) (h.order s 2).1 (h.inverse s).1 (h.order s k).1,
    ?_,h.velocity,fun _ => h.displacement_derivative,fun _ => h.displacement_moment⟩
  intro s hs z hz hw
  rw [path_eq y hs]
  exact S.label_variation c (h.valid s) (h.order s 2).1 (h.inverse s).1 hz hw

end OrbitBank.Flow

end QG.Scalar.Dynamics.Einstein
