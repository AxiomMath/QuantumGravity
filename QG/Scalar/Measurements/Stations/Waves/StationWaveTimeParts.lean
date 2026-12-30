import QG.Scalar.Measurements.Stations.Waves.StationWaveMomentColumn

/-! Transfer two temporal derivatives to the compact Fourier test. -/

noncomputable section

open Set MeasureTheory Filter
open scoped ContDiff Interval Topology

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

theorem stationWaveTimeParts {l : ℝ} (hl : 0 < l) (k : ℤ)
    {f : ℝ → ℂ} (hf : ∀ t ∈ Icc (0:ℝ) l, ContDiffAt ℝ 2 f t)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hs : tsupport ψ ⊆ Ioo 0 l) :
    let a : ℂ := 2 * Real.pi * Complex.I * k / l
    let Z := fun g : ℝ → ℝ => ∫ t in (0:ℝ)..l,
      f t * (g t : ℂ) * (fourier k (t : AddCircle l) : ℂ)
    (∫ t in (0:ℝ)..l,
      deriv (deriv f) t * (ψ t : ℂ) * (fourier k (t : AddCircle l) : ℂ)) =
      Z (deriv (deriv ψ)) + 2*a*Z (deriv ψ) + a^2*Z ψ := by
  intro a Z
  let Q (t : ℝ) : ℂ := fourier k (t : AddCircle l)
  let P (t : ℝ) := (ψ t : ℂ) * Q t
  let P₁ (t : ℝ) := ((deriv ψ t : ℝ) : ℂ) * Q t + a * ((ψ t : ℂ) * Q t)
  let P₂ (t : ℝ) := ((deriv (deriv ψ) t : ℝ) : ℂ) * Q t + 2*a*(((deriv ψ t : ℝ) : ℂ) * Q t) +
    a^2*((ψ t : ℂ) * Q t)
  have hQ (t : ℝ) : HasDerivAt Q (a * Q t) t := hasDerivAt_fourier l k t
  have hQContinuous : Continuous Q :=
    continuous_iff_continuousAt.mpr fun t => (hQ t).continuousAt
  have hψ₁ : ContDiff ℝ ∞ (deriv ψ) := (contDiff_infty_iff_deriv.mp hψ).2
  have hψ₂ : ContDiff ℝ ∞ (deriv (deriv ψ)) := (contDiff_infty_iff_deriv.mp hψ₁).2
  have hP (t : ℝ) : HasDerivAt P (P₁ t) t := by
    convert ((hψ.differentiable (by simp) t).hasDerivAt.ofReal_comp).mul (hQ t) using 1
    dsimp [P₁]
    ring
  have hP₁ (t : ℝ) : HasDerivAt P₁ (P₂ t) t := by
    have hProd := ((hψ₁.differentiable (by simp) t).hasDerivAt.ofReal_comp).mul (hQ t)
    have hBase := ((hψ.differentiable (by simp) t).hasDerivAt.ofReal_comp).mul (hQ t)
    convert hProd.add (hBase.const_mul a) using 1
    dsimp [P₂]
    ring
  have hP₁Continuous : Continuous P₁ :=
    continuous_iff_continuousAt.mpr fun t => (hP₁ t).continuousAt
  have hTestContinuous (g : ℝ → ℝ) (hg : Continuous g) : Continuous (fun t => (g t : ℂ) * Q t) :=
    (Complex.continuous_ofReal.comp hg).mul hQContinuous
  have hP₂Continuous : Continuous P₂ := by
    exact ((hTestContinuous _ hψ₂.continuous).add
      ((hTestContinuous _ hψ₁.continuous).const_mul (2*a))).add
      ((hTestContinuous _ hψ.continuous).const_mul (a^2))
  have hEnd {t : ℝ} (ht : t ∉ Ioo (0:ℝ) l) : P t = 0 ∧ P₁ t = 0 := by
    have he : ψ =ᶠ[𝓝 t] fun _ => 0 := notMem_tsupport_iff_eventuallyEq.mp (fun h => ht (hs h))
    have hZero : ψ t = 0 := he.eq_of_nhds
    have hDerivZero : deriv ψ t = 0 := by simpa only [deriv_const] using he.deriv_eq
    simp [P, P₁, hZero, hDerivZero]
  have hLeft := hEnd (t := 0) (by simp)
  have hRight := hEnd (t := l) (by simp)
  have hf₁ (t : ℝ) (ht : t ∈ Icc (0:ℝ) l) : ContDiffAt ℝ 1 (deriv f) t :=
    (hf t ht).derivWithin (by norm_num)
  have hf₂ (t : ℝ) (ht : t ∈ Icc (0:ℝ) l) : ContDiffAt ℝ 0 (deriv (deriv f)) t :=
    (hf₁ t ht).derivWithin (by norm_num)
  have hfContinuous : ContinuousOn f (Icc (0:ℝ) l) :=
    fun t ht => (hf t ht).continuousAt.continuousWithinAt
  have hf₁Continuous : ContinuousOn (deriv f) (Icc (0:ℝ) l) :=
    fun t ht => (hf₁ t ht).continuousAt.continuousWithinAt
  have hf₂Continuous : ContinuousOn (deriv (deriv f)) (Icc (0:ℝ) l) :=
    fun t ht => (hf₂ t ht).continuousAt.continuousWithinAt
  have hParts {u u' v v' : ℝ → ℂ}
      (hu : ∀ t ∈ Icc (0:ℝ) l, HasDerivAt u (u' t) t)
      (hv : ∀ t ∈ Icc (0:ℝ) l, HasDerivAt v (v' t) t)
      (hu' : ContinuousOn u' (Icc (0:ℝ) l)) (hv' : ContinuousOn v' (Icc (0:ℝ) l))
      (h₀ : u 0 = 0) (hl₀ : u l = 0) :
      (∫ t in (0:ℝ)..l, v' t * u t) = -(∫ t in (0:ℝ)..l, v t * u' t) := by
    have hp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (fun t ht => hu t (by rwa [uIcc_of_le hl.le] at ht))
      (fun t ht => hv t (by rwa [uIcc_of_le hl.le] at ht))
      (hu'.intervalIntegrable_of_Icc hl.le) (hv'.intervalIntegrable_of_Icc hl.le)
    simp only [h₀, hl₀, zero_mul, sub_self, zero_sub] at hp
    simpa only [mul_comm] using hp
  have hFirst := hParts (u := P) (u' := P₁) (v := deriv f) (v' := deriv (deriv f))
    (fun t _ => hP t) (fun t ht => ((hf₁ t ht).differentiableAt (by norm_num)).hasDerivAt)
    hP₁Continuous.continuousOn hf₂Continuous hLeft.1 hRight.1
  have hSecond := hParts (u := P₁) (u' := P₂) (v := f) (v' := deriv f)
    (fun t _ => hP₁ t) (fun t ht => ((hf t ht).differentiableAt (by norm_num)).hasDerivAt)
    hP₂Continuous.continuousOn hf₁Continuous hLeft.2 hRight.2
  let F (g : ℝ → ℝ) (t : ℝ) := f t * (g t : ℂ) * Q t
  have hInt (g : ℝ → ℝ) (hg : Continuous g) : IntervalIntegrable (F g) volume 0 l :=
    ((hfContinuous.mul (Complex.continuous_ofReal.comp hg).continuousOn).mul
      hQContinuous.continuousOn).intervalIntegrable_of_Icc hl.le
  have hInt₀ := hInt _ hψ.continuous
  have hInt₁ := hInt _ hψ₁.continuous
  have hInt₂ := hInt _ hψ₂.continuous
  calc
    _ = ∫ t in (0:ℝ)..l, deriv (deriv f) t * P t := by
      apply intervalIntegral.integral_congr
      intro t _
      exact mul_assoc ..
    _ = ∫ t in (0:ℝ)..l, f t * P₂ t := by rw [hFirst, hSecond, neg_neg]
    _ = ∫ t in (0:ℝ)..l, F (deriv (deriv ψ)) t + 2*a*F (deriv ψ) t + a^2*F ψ t := by
      apply intervalIntegral.integral_congr
      intro t _
      dsimp [F, P₂]
      ring
    _ = _ := by
      rw [intervalIntegral.integral_add (hInt₂.add (hInt₁.const_mul (2*a)))
          (hInt₀.const_mul (a^2)),
        intervalIntegral.integral_add hInt₂ (hInt₁.const_mul (2*a)),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

end QG.Scalar.Measurements.Stations
