import QG.Scalar.BlackHoles.Barriers.RadialWaves.Iteration
import QG.Scalar.BlackHoles.Barriers.RadialWaves.ScaledKernel
import QG.Scalar.BlackHoles.Barriers.RadialWaves.Tortoise

/-! Put t = log(z(r-2)). Then z x = exp t + 2 z t + δ(z). We absorb δ in
the second amplitude, so the Volterra kernel has no frequency-dependent
oscillation at the exponential scale exp t. -/

noncomputable section
open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH
open scoped Topology ComplexConjugate

namespace QG.Scalar.Barriers

open Set
open scoped ContDiff

theorem scaledKernel_on (a c : ℝ) {x : ℝ} (hx : 0 < x) :
    ∃ U m, (x : ℂ) ∈ U ∧ KernelOn (scaledKernel a c) U m := by
  obtain ⟨U, hu, hxU, hz, m, hc, hi, hp, hb⟩ := scaledKernel_bound a c hx
  refine ⟨U, m, hxU, hu, hc, hi, hp, hb,
    fun z h _ hf => scaledKernel_continuous a c (hz z h) hf,
    fun t z h _ hf => scaledKernel_diff a c t (hz z h) hf, ?_⟩
  intro z _ t f y hf
  have h₁ : HasSum (fun n => (f n).1) y.1 :=
    hf.map (ContinuousLinearMap.fst ℂ ℂ ℂ) continuous_fst
  have h₂ : HasSum (fun n => (f n).2) y.2 :=
    hf.map (ContinuousLinearMap.snd ℂ ℂ ℂ) continuous_snd
  let p := 2 * Complex.I * scaledPhase z t
  let w := scaledWeight a c z t
  exact ((h₁.add (h₂.mul_left (Complex.exp (-p)))).mul_left w).prodMk
    (((h₁.mul_left (Complex.exp p)).add h₂).mul_left (-w))

def scaledTime (z x : ℝ) := Real.log (z * (radius x - 2))
def phaseShift (z : ℝ) := 2 * z * (1 - Real.log (2*z))
def radialPotential (a c x : ℝ) :=
  (1 - 2 / radius x) * (a / radius x ^ 2 + c / radius x ^ 3)

variable {z : ℝ}

theorem scaledTime_deriv (hz : 0 < z) (x : ℝ) :
    HasDerivAt (scaledTime z) (radius x)⁻¹ x := by
  have hr := radius_gt x
  have h := (((hasDerivAt_radius x).sub_const 2).const_mul z).log
    (mul_pos hz (sub_pos.mpr hr)).ne'
  unfold scaledTime
  convert h using 1
  field_simp [show 0 < radius x by linarith, (sub_pos.mpr hr).ne']

theorem scaledTime_left (hz : 0 < z) : Tendsto (scaledTime z) atBot atBot := by
  apply Real.tendsto_log_nhdsGT_zero.comp
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, .of_forall fun x =>
    mul_pos hz (sub_pos.mpr (radius_gt x))⟩
  simpa only [sub_self, mul_zero] using
    (tendsto_radius_atBot.sub_const 2).const_mul z

theorem scaledTime_right (hz : 0 < z) : Tendsto (scaledTime z) atTop atTop :=
  Real.tendsto_log_atTop.comp ((tendsto_atTop_add_const_right atTop (-2) tendsto_radius_atTop).const_mul_atTop hz)

theorem scaledPhase_eq (hz : 0 < z) (x : ℝ) :
    scaledPhase z (scaledTime z x) = ↑(z * x - phaseShift z) := by
  have hr := sub_pos.mpr (radius_gt x)
  have ht := tortoise_radius x
  rw [tortoise, show radius x / 2 - 1 = (radius x - 2) / 2 by ring,
    Real.log_div hr.ne' (by norm_num)] at ht
  unfold scaledPhase scaledTime phaseShift
  rw [Real.exp_log (mul_pos hz hr), Real.log_mul hz.ne' hr.ne',
    Real.log_mul (by norm_num : (2:ℝ) ≠ 0) hz.ne']
  norm_cast
  linear_combination z * ht

theorem scaledWeight_eq (a c : ℝ) (hz : 0 < z) (x : ℝ) :
    ((radius x : ℂ)⁻¹ * scaledWeight a c z (scaledTime z x)) =
      radialPotential a c x / (2 * Complex.I * z) := by
  have hr := sub_pos.mpr (radius_gt x)
  have hr₀ : (radius x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have hz₀ := Complex.ofReal_ne_zero.mpr hz.ne'
  simp only [scaledWeight, scaledTime, Real.exp_log (mul_pos hz hr), radialPotential,
    Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_sub,
    Complex.ofReal_one, Complex.ofReal_add, Complex.ofReal_ofNat]
  rw [show (z : ℂ) * (radius x - 2) + 2*z = z * radius x by ring]
  field_simp [Complex.I_ne_zero]

def incidentPair : ℂ × ℂ := (1, 0)

theorem norm_incidentPair : ‖incidentPair‖ ≤ 1 := by simp [incidentPair, Prod.norm_def]

def running (a c z x : ℝ) : ℂ × ℂ :=
  seriesWave (scaledKernel a c) incidentPair z (scaledTime z x)

def outgoing (a c z : ℝ) : ℂ × ℂ :=
  exitWave (scaledKernel a c) incidentPair z

theorem running_limits (a c : ℝ) (hz : 0 < z) :
    Tendsto (running a c z) atBot (𝓝 incidentPair) ∧
    Tendsto (running a c z) atTop (𝓝 (outgoing a c z)) := by
  obtain ⟨_, _, h, hk⟩ := scaledKernel_on a c hz
  exact ⟨(series_in hk norm_incidentPair h).comp (scaledTime_left hz),
    (series_out hk norm_incidentPair h).comp (scaledTime_right hz)⟩

theorem outgoing_smooth (a c : ℝ) (j : ℕ) :
    ContDiffOn ℝ j (outgoing a c) (Ioi 0) := by
  intro x hx
  obtain ⟨U, m, hxU, hk⟩ := scaledKernel_on a c hx
  have hd := (exitWave_diff hk norm_incidentPair).analyticAt (hk.isOpen.mem_nhds hxU)
  exact ((hd.contDiffAt.restrict_scalars ℝ).comp x
    Complex.ofRealCLM.contDiff.contDiffAt).contDiffWithinAt

theorem running_deriv (a c : ℝ) (hz : 0 < z) (x : ℝ) :
    HasDerivAt (running a c z)
      ((radius x)⁻¹ • scaledKernel a c z (scaledTime z x) (running a c z x)) x := by
  obtain ⟨_, _, h, hk⟩ := scaledKernel_on a c hz
  exact (series_deriv hk norm_incidentPair h _).scomp x (scaledTime_deriv hz x)

end QG.Scalar.Barriers
