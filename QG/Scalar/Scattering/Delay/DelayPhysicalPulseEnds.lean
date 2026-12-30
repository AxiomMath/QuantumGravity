import QG.Scalar.Scattering.Delay.DelayPhysicalPulse
import QG.Scalar.Scattering.Radial.OccupationRadialEnergyLimits
import QG.Spectral.Powers

/-! The physical pulse satisfies the canonical shifted graph end test. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Scattering

open ScalarModel Recognition Canonical.RadialDelay Canonical.LogMass

variable {c : Constants} {x : Realized c} {M : UpperMesh}

open private fockEnergy_nonnegative from QG.Scalar.Scattering.Radial.OccupationRadialEnergyLimits

private theorem delayPhysicalPulse_strong (p : Packets x) (A : CollisionData)
    (d : Design c M) (ϑ : Cutoff) (out inverse : Bool) (v : x.H.E) :
    let U := if inverse then (delayPhysicalPulse p A d ϑ).symm else delayPhysicalPulse p A d ϑ
    Tendsto (fun t => x.F.free (-t) (U (x.F.free t v))) (times out) (𝓝 v) := by
  let U := if inverse then (delayPhysicalPulse p A d ϑ).symm else delayPhysicalPulse p A d ϑ
  have h0 : radialFockEnergySymbol 0 0 = (1 : ℝ → ℂ) := by
    funext e
    simp [radialFockEnergySymbol]
  have hw : Graph (x.F.energy.mult (radialFockEnergySymbol 0 0)) v v := by
    rw [h0]
    exact QG.Spectral.graphOne x.F.energy v
  obtain ⟨y, hy, ht⟩ := delayPhysicalPulse_homogeneous_tendsto p A d ϑ out inverse 0 hw
  change ∀ t, Graph (x.F.energy.mult (radialFockEnergySymbol 0 0))
    (x.F.free (-t) (U (x.F.free t v)) - v) (y t) at hy
  rw [h0] at hy
  have h (t : ℝ) : y t = x.F.free (-t) (U (x.F.free t v)) - v :=
    QG.Spectral.graphUnique (hy t) (QG.Spectral.graphOne x.F.energy _)
  simpa only [sub_add_cancel, zero_add] using (ht.congr h).add_const v

private theorem shiftedPower_le (q e : ℝ) (hq : 0 ≤ q) (he : 0 ≤ e) :
    ‖QG.Spectral.powerSymbol q e‖ ≤ (2 : ℝ) ^ q * ‖((1 : ℝ → ℂ) + radialFockEnergySymbol 0 q) e‖ := by
  simp only [QG.Spectral.powerSymbol, radialFockEnergySymbol, Pi.add_apply, Pi.one_apply, zero_add,
    ← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real]
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _),
    Real.norm_of_nonneg (by positivity)]
  by_cases h : e ≤ 1
  · exact (Real.rpow_le_rpow (by positivity) (by linarith) hq).trans
      (le_mul_of_one_le_right (by positivity) (by have := Real.rpow_nonneg he q; linarith))
  · calc
      _ ≤ (2 * e) ^ q := Real.rpow_le_rpow (by positivity) (by linarith [lt_of_not_ge h]) hq
      _ = (2 : ℝ) ^ q * e ^ q := Real.mul_rpow (by norm_num) he
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)

private theorem delayPhysicalPulse_translates (p : Packets x) (A : CollisionData)
    (d : Design c M) (ϑ : Cutoff) (out inverse : Bool) :
    let U := if inverse then (delayPhysicalPulse p A d ϑ).symm else delayPhysicalPulse p A d ϑ
    Canonical.RadialGroup.translates x U out 1 := by
  let U := if inverse then (delayPhysicalPulse p A d ϑ).symm else delayPhysicalPulse p A d ϑ
  have hstrong (v : x.H.E) :
      Tendsto (fun t => x.F.free (-t) (U (x.F.free t v))) (times out) (𝓝 v) :=
    delayPhysicalPulse_strong p A d ϑ out inverse v
  refine ⟨fun v => by simpa only [one_apply_eq_self] using hstrong v, ?_⟩
  intro q hq v ε hε
  let A₀ := x.F.energy
  let g := radialFockEnergySymbol 0 q
  let f := QG.Spectral.powerSymbol q
  have hg := radialFockEnergySymbol_measurable 0 q
  have hf := QG.Spectral.powerMeas q
  obtain ⟨w, hw⟩ := QG.Spectral.graphExists.mp v.property
  have hc : ∀ᵐ e ∂A₀.law v.val, ‖g e‖ ≤ 1 * ‖f e‖ := by
    filter_upwards [positiveAE (fockEnergy_nonnegative x.F) v.val] with e he
    simp only [g, f, radialFockEnergySymbol, QG.Spectral.powerSymbol, zero_add, one_mul,
      Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg he _),
      Real.norm_of_nonneg (Real.rpow_nonneg (by positivity : 0 ≤ 1 + e) _)]
    exact Real.rpow_le_rpow he (by linarith) hq.le
  obtain ⟨wg, hwg, _⟩ := QG.Spectral.graphOfDomination hg hf hw zero_le_one hc
  obtain ⟨z, hz, ht⟩ := delayPhysicalPulse_homogeneous_tendsto p A d ϑ out inverse q hwg
  let V (t : ℝ) := x.F.free (-t) (U (x.F.free t v.val)) - v.val
  have hV : Tendsto V (times out) (𝓝 0) := by
    simpa only [V, sub_self] using (hstrong v.val).sub_const v.val
  have hsmall : ∀ᶠ t in times out, (2 : ℝ) ^ q * ‖V t + z t‖ < ε := by
    have h := (hV.add ht).norm.const_mul ((2 : ℝ) ^ q)
    simp only [add_zero, norm_zero, mul_zero] at h
    exact h.eventually_lt_const hε
  filter_upwards [hsmall] with t htt
  have hh : Graph (A₀.mult ((1 : ℝ → ℂ) + g)) (V t) (V t + z t) :=
    QG.Spectral.graphAdd bbOne.1 hg (QG.Spectral.graphOne A₀ (V t)) (hz t)
  have hdom : ∀ᵐ e ∂A₀.law (V t), ‖f e‖ ≤ (2 : ℝ) ^ q * ‖((1 : ℝ → ℂ) + g) e‖ :=
    (positiveAE (fockEnergy_nonnegative x.F) (V t)).mono fun e he => shiftedPower_le q e hq.le he
  obtain ⟨y, hy, hyb⟩ := QG.Spectral.graphOfDomination hf (bbOne.1.add hg) hh (by positivity) hdom
  refine ⟨y, ?_, hyb.trans htt.le⟩
  simp only [one_apply_eq_self]
  change Graph (A₀.mult f) (V t) y
  exact hy

/-- Both signed free-end tests for the physical delayed pulse and its inverse. -/
theorem delayPhysicalPulse_trivialEnds (p : Packets x) (A : CollisionData)
    (d : Design c M) (ϑ : Cutoff) :
    Canonical.RadialGroup.trivialEnds x (delayPhysicalPulse p A d ϑ) :=
  fun out => ⟨delayPhysicalPulse_translates p A d ϑ out false,
    delayPhysicalPulse_translates p A d ϑ out true⟩

end QG.Scalar.Scattering
