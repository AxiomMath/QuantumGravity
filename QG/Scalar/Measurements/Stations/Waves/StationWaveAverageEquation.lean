import QG.Scalar.Measurements.Stations.Waves.StationWaveAverageRadial
import QG.Scalar.Measurements.Stations.Waves.StationWaveTimeParts
import QG.Scalar.Measurements.Stations.Waves.StationWavePotential

/-! At fixed radius the regular coefficient acts by multiplication
on the time test. The singular coefficient retains its sign. -/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology ContDiff

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false
set_option maxHeartbeats 1600000

open ScalarModel.Null

/-- The correction to the constant centrifugal coefficient B involves
the same average with a modified time test. -/
theorem stationWaveAverageEquation {d l : ℝ} (hl : 0 < l) (k : ℤ) (B : ℝ)
    {Y : ℝ × ℝ → ℂ} {m : ModeIndex} {u v : ℝ × ℝ → ℝ}
    (field : ∀ p ∈ Icc (0:ℝ) l ×ˢ Ioo (0:ℝ) d, ContDiffAt ℝ 2 Y p ∧
      deriv (deriv (fun r => Y (p.1,r))) p.2 =
        deriv (deriv (fun t => Y (t,p.2))) p.1 +
        (stationWavePotential id u v m p : ℂ) * Y p)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hs : tsupport ψ ⊆ Ioo 0 l)
    {r : ℝ} (hr : r ∈ Ioo (0:ℝ) d)
    (hu : ContinuousOn (fun t => u (t,r)) (Icc (0:ℝ) l))
    (hv : ContinuousOn (fun t => v (t,r)) (Icc (0:ℝ) l)) :
    let a : ℂ := 2 * Real.pi * Complex.I * k / l
    let G := stationWaveAverage l k Y
    let Z := fun φ => G φ r
    r^2 • deriv (deriv (G ψ)) r - (angular m * B) • Z ψ =
      r^2 • (Z (deriv (deriv ψ)) + 2*a*Z (deriv ψ) + a^2*Z ψ +
        Z (fun t => v (t,r)*ψ t)) -
        angular m • Z (fun t => (B - (1+r^2*u (t,r)))*ψ t) := by
  intro a G Z
  let f := fun t => Y (t,r)
  let A := fun t => B - (1+r^2*u (t,r))
  let T := fun t => deriv (deriv f) t * (ψ t : ℂ) * (fourier k (t : AddCircle l) : ℂ)
  have hf (t) (ht : t ∈ Icc (0:ℝ) l) : ContDiffAt ℝ 2 f t :=
    (field (t,r) ⟨ht,hr⟩).1.comp t (contDiffAt_id.prodMk contDiffAt_const)
  have hc : ContinuousOn f (Icc (0:ℝ) l) :=
    fun t ht => (hf t ht).continuousAt.continuousWithinAt
  have h₁ : ContinuousOn (deriv (deriv f)) (Icc (0:ℝ) l) := by
    intro t ht
    have h : ContDiffAt ℝ 1 (deriv f) t := (hf t ht).derivWithin (by norm_num)
    exact (h.derivWithin (m := 0) (by norm_num)).continuousAt.continuousWithinAt
  have hQ : Continuous (fun t : ℝ => (fourier k (t : AddCircle l) : ℂ)) :=
    (map_continuous (fourier k)).comp (AddCircle.continuous_mk' l)
  have hT : IntervalIntegrable T volume 0 l :=
    ((h₁.mul (Complex.continuous_ofReal.comp hψ.continuous).continuousOn).mul
      hQ.continuousOn).intervalIntegrable_of_Icc hl.le
  let L (χ : ℝ → ℝ) (t : ℝ) := f t * (χ t : ℂ) * (fourier k (t : AddCircle l) : ℂ)
  have hL {χ : ℝ → ℝ} (hχ : ContinuousOn χ (Icc (0:ℝ) l)) :
      IntervalIntegrable (L χ) volume 0 l :=
    ((hc.mul (Complex.continuous_ofReal.comp_continuousOn hχ)).mul
      hQ.continuousOn).intervalIntegrable_of_Icc hl.le
  have hA : ContinuousOn A (Icc (0:ℝ) l) :=
    continuousOn_const.sub (continuousOn_const.add (continuousOn_const.mul hu))
  have ht : IntervalIntegrable (L (fun s => v (s,r)*ψ s)) volume 0 l :=
    hL (hv.mul hψ.continuous.continuousOn)
  have ha : IntervalIntegrable (L (fun s => A s*ψ s)) volume 0 l :=
    hL (hA.mul hψ.continuous.continuousOn)
  have hp := hL hψ.continuous.continuousOn
  have hD := (stationWaveAverageRadial hl k (d := d) (Y := Y)
    (fun p h => (field p h).1) hψ.continuous hr).2.deriv
  have hI : (∫ t in (0:ℝ)..l, T t) =
      Z (deriv (deriv ψ)) + 2*a*Z (deriv ψ) + a^2*Z ψ :=
    stationWaveTimeParts hl k hf hψ hs
  change r^2 • deriv (deriv (stationWaveAverage l k Y ψ)) r - _ = _
  rw [hD,← hI]
  let R (t : ℝ) := T t + L (fun s => v (s,r)*ψ s) t
  have he : r^2 • stationWaveAverage l k
      (fun p => deriv (deriv (fun x => Y (p.1,x))) p.2) ψ r =
      r^2 • (∫ t in (0:ℝ)..l, R t) -
        angular m • (∫ t in (0:ℝ)..l, L (fun s => A s*ψ s) t) +
        (angular m * B) • (∫ t in (0:ℝ)..l, L ψ t) := by
    erw [stationWaveAverage, ← intervalIntegral.integral_smul,
      ← intervalIntegral.integral_smul, ← intervalIntegral.integral_smul,
      ← intervalIntegral.integral_smul,
      ← intervalIntegral.integral_sub ((hT.add ht).smul (r^2)) (ha.smul (angular m)),
      ← intervalIntegral.integral_add (((hT.add ht).smul (r^2)).sub (ha.smul (angular m))) (hp.smul (angular m*B))]
    apply intervalIntegral.integral_congr
    intro t ht'
    rw [uIcc_of_le hl.le] at ht'
    have hEq := (field (t,r) ⟨ht',hr⟩).2
    dsimp only at hEq ⊢
    rw [hEq]
    simp only [Pi.smul_apply, L, T, f, A, stationWavePotential, id, Complex.real_smul,
      Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_sub,
      Complex.ofReal_pow, Complex.ofReal_one]
    have hr₀ : (r:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.1.ne'
    field_simp
    ring
  erw [he,add_sub_cancel_right]
  dsimp only [R]
  rw [intervalIntegral.integral_add hT ht]
  rfl

end QG.Scalar.Measurements.Stations
