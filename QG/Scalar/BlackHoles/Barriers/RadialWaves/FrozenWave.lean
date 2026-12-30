import QG.Scalar.BlackHoles.Barriers.RadialWaves.FrozenWaveKernel
import QG.Scalar.BlackHoles.Barriers.RadialWaves.RadialWave

/-! Reconstruction of a stationary wave from the frozen Volterra amplitudes. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH
open scoped Topology ContDiff

namespace QG.Scalar.Barriers

private def frozenRunning (V : ℝ → ℝ) (k : ℝ) : ℝ → ℂ × ℂ :=
  seriesWave (frozenKernel V k) incidentPair 0

private def frozenForward (V : ℝ → ℝ) (k : ℝ) (x : ℝ) : ℂ :=
  (frozenRunning V k x).1 * cis (k*x)

private def frozenBackward (V : ℝ → ℝ) (k : ℝ) (x : ℝ) : ℂ :=
  (frozenRunning V k x).2 * cis (-k*x)

def frozenWave (V : ℝ → ℝ) (k : ℝ) (x : ℝ) : ℂ :=
  frozenForward V k x + frozenBackward V k x

private theorem frozen_cis_mul (a b : ℝ) : cis a * cis b = cis (a+b) := by
  simp only [cis, Complex.ofReal_add, mul_add, Complex.exp_add]

variable {V M : ℝ → ℝ} {k : ℝ}

private theorem frozen_components (h : KernelOn (frozenKernel V k) univ M) (x : ℝ) :
    let source := (V x : ℂ) / (2 * Complex.I * k) * frozenWave V k x
    HasDerivAt (frozenForward V k) (source + Complex.I * k * frozenForward V k x) x ∧
    HasDerivAt (frozenBackward V k) (-source - Complex.I * k * frozenBackward V k x) x := by
  let q := frozenRunning V k x
  let w := (V x : ℂ) / (2 * Complex.I * k)
  have hd : HasDerivAt (frozenRunning V k) (frozenKernel V k 0 x q) x :=
    series_deriv h norm_incidentPair (mem_univ 0) x
  have h₁ : HasDerivAt (fun t => (frozenRunning V k t).1) (w * (q.1 + cis (-2*k*x) * q.2)) x :=
    (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt x hd
  have h₂ : HasDerivAt (fun t => (frozenRunning V k t).2) (-w * (cis (2*k*x) * q.1 + q.2)) x :=
    (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt x hd
  have hp : cis (-2*k*x) * cis (k*x) = cis (-k*x) := by
    rw [frozen_cis_mul, show -2*k*x+k*x = -k*x by ring]
  have hq : cis (2*k*x) * cis (-k*x) = cis (k*x) := by
    rw [frozen_cis_mul, show 2*k*x + -k*x = k*x by ring]
  dsimp only [frozenWave, frozenForward, frozenBackward]
  constructor
  · convert! h₁.mul (hasDerivAt_cis k x) using 1
    change w * (q.1 * cis (k*x) + q.2 * cis (-k*x)) + Complex.I * k * (q.1 * cis (k*x)) =
      w * (q.1 + cis (-2*k*x) * q.2) * cis (k*x) + q.1 * (Complex.I * k * cis (k*x))
    linear_combination -w * q.2 * hp
  · convert! h₂.mul (hasDerivAt_cis (-k) x) using 1
    rw [Complex.ofReal_neg]
    change -(w * (q.1 * cis (k*x) + q.2 * cis (-k*x))) - Complex.I * k * (q.2 * cis (-k*x)) =
      -w * (cis (2*k*x) * q.1 + q.2) * cis (-k*x) + q.2 * (Complex.I * (-(k : ℂ)) * cis (-k*x))
    linear_combination w * q.1 * hq

private theorem frozen_deriv (h : KernelOn (frozenKernel V k) univ M) (x : ℝ) :
    HasDerivAt (frozenWave V k)
      (Complex.I * k * (frozenForward V k x - frozenBackward V k x)) x := by
  obtain ⟨hp, hq⟩ := frozen_components h x
  convert! hp.add hq using 1
  ring

private theorem frozen_second (hk : 0 < k) (h : KernelOn (frozenKernel V k) univ M) (x : ℝ) :
    HasDerivAt (deriv (frozenWave V k)) ((V x - (k : ℂ)^2) * frozenWave V k x) x := by
  obtain ⟨hp, hq⟩ := frozen_components h x
  rw [funext fun t => (frozen_deriv h t).deriv]
  convert (hp.sub hq).const_mul (Complex.I * k) using 1
  have hk' := Complex.ofReal_ne_zero.mpr hk.ne'
  rw [show frozenWave V k x = frozenForward V k x + frozenBackward V k x from rfl]
  field_simp [Complex.I_ne_zero]
  ring_nf
  simp [Complex.I_sq]
  ring

private theorem frozen_varying_plane {f : Wave} {a : ℂ} {D : Filter ℝ}
    (h : Tendsto f D (𝓝 a)) (k : ℝ) :
    Tendsto (fun x => f x * cis (k*x) - a * cis (k*x)) D (𝓝 0) := by
  have hbound : IsBoundedUnder (· ≤ ·) D (norm ∘ fun x => cis (k*x)) :=
    isBoundedUnder_of ⟨1, fun x => (norm_cis _).le⟩
  have hdiff : Tendsto (fun x => f x - a) D (𝓝 0) := by
    simpa only [sub_self] using h.sub_const a
  simpa only [sub_mul] using hdiff.zero_mul_isBoundedUnder_le hbound

private theorem frozen_asymptote (h : KernelOn (frozenKernel V k) univ M) {D : Filter ℝ}
    {v : ℂ × ℂ} (hv : Tendsto (frozenRunning V k) D (𝓝 v)) :
    asymptote (frozenWave V k) k D v.1 v.2 := by
  let e₁ : Wave := fun x => frozenForward V k x - v.1 * cis (k*x)
  let e₂ : Wave := fun x => frozenBackward V k x - v.2 * cis (-k*x)
  let e : Wave := fun x => frozenWave V k x - v.1 * cis (k*x) - v.2 * cis (-k*x)
  have h₁ : Tendsto e₁ D (𝓝 0) := frozen_varying_plane ((continuous_fst.tendsto v).comp hv) k
  have h₂ : Tendsto e₂ D (𝓝 0) := frozen_varying_plane ((continuous_snd.tendsto v).comp hv) (-k)
  change Tendsto e D (𝓝 0) ∧ Tendsto (deriv e) D (𝓝 0)
  constructor
  · have hab := h₁.add h₂
    rw [add_zero] at hab
    refine hab.congr' (.of_forall fun x => ?_)
    dsimp only [e, e₁, e₂, frozenWave]
    ring
  · have hab := (h₁.sub h₂).const_mul (Complex.I * k)
    rw [sub_zero, mul_zero] at hab
    refine hab.congr' (.of_forall fun x => ?_)
    have hd := (((frozen_deriv h x).sub ((hasDerivAt_cis k x).const_mul v.1)).sub
      ((hasDerivAt_cis (-k) x).const_mul v.2)).deriv
    change deriv e x = _ at hd
    rw [hd, Complex.ofReal_neg]
    dsimp only [e₁, e₂]
    ring

/-- The frozen Volterra exit coefficients are those of the incoming-normalized
solution for every continuous integrable real potential. -/
theorem frozenWave_spec {V : ℝ → ℝ} {k : ℝ} (hk : 0 < k) (hv : Continuous V)
    (hi : Integrable V) : let f := frozenWave V k; ContDiff ℝ 2 f ∧
    (∀ x, -iteratedDeriv 2 f x + V x * f x = (k : ℂ)^2 * f x) ∧
    asymptote f k atBot 1 0 ∧ asymptote f k atTop (frozenExit V k).1 (frozenExit V k).2 ∧
    ‖(frozenExit V k).1‖^2 - ‖(frozenExit V k).2‖^2 = 1 := by
  let m (x : ℝ) := |V x| / k
  have h := frozenKernel_on hk hv (M := m) (hv.abs.div_const k) (hi.abs.div_const k)
    (fun x => (div_mul_cancel₀ _ hk.ne').symm.le)
  have hs : ContDiff ℝ 2 (frozenWave V k) := by
    have hd : Differentiable ℝ (frozenWave V k) := fun x => (frozen_deriv h x).differentiableAt
    rw [show (2 : ℕ∞ω) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
    refine ⟨hd, by simp, contDiff_one_iff_deriv.mpr ⟨fun x => (frozen_second hk h x).differentiableAt, ?_⟩⟩
    rw [funext fun x => (frozen_second hk h x).deriv]
    exact ((Complex.continuous_ofReal.comp hv).sub continuous_const).mul hd.continuous
  have he (x : ℝ) : -iteratedDeriv 2 (frozenWave V k) x + V x * frozenWave V k x =
      (k : ℂ)^2 * frozenWave V k x := by
    rw [show 2 = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, (frozen_second hk h x).deriv]
    ring
  have hin : asymptote (frozenWave V k) k atBot 1 0 := by
    simpa only [incidentPair] using frozen_asymptote h (series_in h norm_incidentPair (mem_univ 0))
  have hout : asymptote (frozenWave V k) k atTop (frozenExit V k).1 (frozenExit V k).2 :=
    frozen_asymptote h (series_out h norm_incidentPair (mem_univ 0))
  exact ⟨hs, he, hin, hout, flux hk hs he hin hout⟩

theorem frozenWave_exists {V : ℝ → ℝ} {k : ℝ} (hk : 0 < k) (hv : Continuous V)
    (hi : Integrable V) : ∃ f : Wave, ContDiff ℝ 2 f ∧
    (∀ x, -iteratedDeriv 2 f x + V x * f x = (k : ℂ)^2 * f x) ∧
    asymptote f k atBot 1 0 ∧ asymptote f k atTop (frozenExit V k).1 (frozenExit V k).2 ∧
    ‖(frozenExit V k).1‖^2 - ‖(frozenExit V k).2‖^2 = 1 :=
  ⟨frozenWave V k, frozenWave_spec hk hv hi⟩

end QG.Scalar.Barriers
