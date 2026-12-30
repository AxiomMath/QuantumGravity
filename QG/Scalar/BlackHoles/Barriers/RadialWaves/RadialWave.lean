import QG.Scalar.BlackHoles.Barriers.RadialWaves.Scaled
import QG.Scalar.BlackHoles.Barriers.RadialWaves.Flux

/-! Reconstruction of the stationary wave from the two running amplitudes.
The second carrier corrects the phase origin of the scaled radial variable. -/

noncomputable section
open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH
open scoped Topology ComplexConjugate

namespace QG.Scalar.Barriers

open scoped ContDiff

def phaseFactor (z : ℝ) := cis (2 * phaseShift z)

def backwardCarrier (z x : ℝ) := phaseFactor z * cis (-z*x)

def firstWave (a c z x : ℝ) := (running a c z x).1 * cis (z*x)
def secondWave (a c z x : ℝ) := (running a c z x).2 * backwardCarrier z x
def radialWave (a c z x : ℝ) := firstWave a c z x + secondWave a c z x

variable {z : ℝ}

theorem phaseFactor_smooth (j : ℕ) : ContDiffOn ℝ j phaseFactor (Set.Ioi 0) := by
  unfold phaseFactor phaseShift cis
  have hp : ∀ x ∈ Set.Ioi (0:ℝ), 2*x ≠ 0 := fun x hx =>
    mul_ne_zero (by norm_num) (Set.mem_Ioi.mp hx).ne'
  have ht : ContDiffOn ℝ j (fun x : ℝ => 2 * (2 * x * (1 - Real.log (2*x)))) (Set.Ioi 0) :=
    contDiffOn_const.mul ((contDiffOn_const.mul contDiffOn_id).mul
      (contDiffOn_const.sub ((contDiffOn_const.mul contDiffOn_id).log hp)))
  exact (contDiffOn_const.mul (Complex.ofRealCLM.contDiff.comp_contDiffOn ht)).cexp

theorem backwardCarrier_deriv (z x : ℝ) :
    HasDerivAt (backwardCarrier z) (-(Complex.I*z) * backwardCarrier z x) x := by
  unfold backwardCarrier
  simpa only [Complex.ofReal_neg, mul_neg, neg_mul, mul_assoc, mul_left_comm]
    using! (hasDerivAt_cis (-z) x).const_mul (phaseFactor z)

theorem carrier_change (hz : 0 < z) (x : ℝ) :
    let p := 2 * Complex.I * scaledPhase z (scaledTime z x)
    Complex.exp (-p) * cis (z*x) = backwardCarrier z x ∧
      Complex.exp p * backwardCarrier z x = cis (z*x) := by
  simp only [scaledPhase_eq hz, backwardCarrier, phaseFactor, cis, ← Complex.exp_add]
  constructor <;> congr 1 <;> push_cast <;> ring

/-- Variation of constants. The two source terms cancel in the first derivative. -/
theorem component_deriv (a c : ℝ) (hz : 0 < z) (x : ℝ) :
    let source := radialPotential a c x / (2 * Complex.I * z) * radialWave a c z x
    HasDerivAt (firstWave a c z) (source + Complex.I * z * firstWave a c z x) x ∧
    HasDerivAt (secondWave a c z) (-source - Complex.I * z * secondWave a c z x) x := by
  let q := running a c z x
  let p := 2 * Complex.I * scaledPhase z (scaledTime z x)
  let w := scaledWeight a c z (scaledTime z x)
  have hd := running_deriv a c hz x
  have h₁ : HasDerivAt (fun y => (running a c z y).1)
      ((radius x)⁻¹ • (w * (q.1 + Complex.exp (-p) * q.2))) x :=
    (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt x hd
  have h₂ : HasDerivAt (fun y => (running a c z y).2)
      ((radius x)⁻¹ • (-w * (Complex.exp p * q.1 + q.2))) x :=
    (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt x hd
  obtain ⟨hP, hQ⟩ := carrier_change hz x
  have hw : (radius x : ℂ)⁻¹ * w =
      radialPotential a c x / (2 * Complex.I * z) := scaledWeight_eq a c hz x
  simp only [Complex.real_smul, Complex.ofReal_inv] at h₁ h₂
  dsimp only [radialWave, firstWave, secondWave]
  rw [← hw]
  constructor
  · convert! h₁.mul (hasDerivAt_cis z x) using 1
    dsimp only [q, p]
    linear_combination -((radius x : ℂ)⁻¹ * w * (running a c z x).2) * hP
  · convert! h₂.mul (backwardCarrier_deriv z x) using 1
    dsimp only [q, p]
    linear_combination ((radius x : ℂ)⁻¹ * w * (running a c z x).1) * hQ

theorem radialWave_deriv (a c : ℝ) (hz : 0 < z) (x : ℝ) :
    HasDerivAt (radialWave a c z)
      (Complex.I * z * (firstWave a c z x - secondWave a c z x)) x := by
  obtain ⟨hp, hq⟩ := component_deriv a c hz x
  convert! hp.add hq using 1
  ring

theorem radialWave_second (a c : ℝ) (hz : 0 < z) (x : ℝ) :
    HasDerivAt (deriv (radialWave a c z))
      ((radialPotential a c x - (z : ℂ)^2) * radialWave a c z x) x := by
  obtain ⟨hp, hq⟩ := component_deriv a c hz x
  rw [funext fun t => (radialWave_deriv a c hz t).deriv]
  convert (hp.sub hq).const_mul (Complex.I * z) using 1
  have hz' := Complex.ofReal_ne_zero.mpr hz.ne'
  rw [show radialWave a c z x = firstWave a c z x + secondWave a c z x from rfl]
  field_simp [Complex.I_ne_zero]
  ring_nf
  simp [Complex.I_sq]
  ring

theorem radialWave_equation (a c : ℝ) (hz : 0 < z) :
    ContDiff ℝ 2 (radialWave a c z) ∧
      ∀ x, -iteratedDeriv 2 (radialWave a c z) x +
        radialPotential a c x * radialWave a c z x = (z : ℂ)^2 * radialWave a c z x := by
  constructor
  · have hr (x : ℝ) : radius x ≠ 0 := by linarith [radius_gt x]
    have hv : Continuous (radialPotential a c) := by
      unfold radialPotential
      have hc := continuous_radius
      fun_prop (disch := exact fun x => pow_ne_zero _ (hr x))
    have hd : Differentiable ℝ (radialWave a c z) :=
      fun x => (radialWave_deriv a c hz x).differentiableAt
    rw [show (2 : ℕ∞ω) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
    refine ⟨hd, by simp, contDiff_one_iff_deriv.mpr ⟨fun x =>
      (radialWave_second a c hz x).differentiableAt, ?_⟩⟩
    rw [funext fun x => (radialWave_second a c hz x).deriv]
    exact ((Complex.continuous_ofReal.comp hv).sub continuous_const).mul hd.continuous
  · intro x
    rw [show 2 = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one,
      (radialWave_second a c hz x).deriv]
    ring

private theorem varying_plane {g : Wave} {a : ℂ} {D : Filter ℝ} (h : Tendsto g D (𝓝 a)) (k : ℝ) :
    Tendsto (fun x => g x * cis (k*x) - a * cis (k*x)) D (𝓝 0) := by
  have hv : IsBoundedUnder (· ≤ ·) D (norm ∘ fun x => cis (k*x)) :=
    isBoundedUnder_of ⟨1, fun x => (norm_cis _).le⟩
  have hd : Tendsto (fun x => g x - a) D (𝓝 0) := by
    simpa only [sub_self] using h.sub_const a
  simpa only [sub_mul] using hd.zero_mul_isBoundedUnder_le hv

/-- Both errors in the original tortoise coordinate, including the derivative. -/
theorem radialWave_asymptote {a c : ℝ} (hz : 0 < z) {D : Filter ℝ} {v : ℂ × ℂ}
    (hv : Tendsto (running a c z) D (𝓝 v)) :
    asymptote (radialWave a c z) z D v.1 (v.2 * phaseFactor z) := by
  let A := v.1
  let B := v.2 * phaseFactor z
  let e : Wave := fun x => firstWave a c z x - A * cis (z*x)
  let f : Wave := fun x => secondWave a c z x - B * cis (-z*x)
  let err : Wave := fun x => radialWave a c z x - A * cis (z*x) - B * cis (-z*x)
  have he : Tendsto e D (𝓝 0) := varying_plane ((continuous_fst.tendsto v).comp hv) z
  have hf : Tendsto f D (𝓝 0) := by
    simpa only [f, B, secondWave, backwardCarrier, Function.comp_apply, mul_assoc] using
      varying_plane (((continuous_snd.tendsto v).comp hv).mul_const (phaseFactor z)) (-z)
  change Tendsto err D (𝓝 0) ∧ Tendsto (deriv err) D (𝓝 0)
  constructor
  · have h := he.add hf
    rw [add_zero] at h
    refine h.congr' (.of_forall ?_)
    intro x
    dsimp only [e, f, err, radialWave]
    ring
  · have h := (he.sub hf).const_mul (Complex.I * z)
    rw [sub_zero, mul_zero] at h
    refine h.congr' (.of_forall fun x => ?_)
    have hd := (((radialWave_deriv a c hz x).sub
      ((hasDerivAt_cis z x).const_mul A)).sub ((hasDerivAt_cis (-z) x).const_mul B)).deriv
    change deriv err x = _ at hd
    rw [hd, Complex.ofReal_neg]
    dsimp only [e, f]
    ring

theorem radialWave_limits (a c : ℝ) (hz : 0 < z) :
    asymptote (radialWave a c z) z atBot 1 0 ∧
      asymptote (radialWave a c z) z atTop (outgoing a c z).1
        ((outgoing a c z).2 * phaseFactor z) := by
  obtain ⟨hi, ho⟩ := running_limits a c hz
  exact ⟨by simpa only [incidentPair, zero_mul] using radialWave_asymptote hz hi,
    radialWave_asymptote hz ho⟩

end QG.Scalar.Barriers
