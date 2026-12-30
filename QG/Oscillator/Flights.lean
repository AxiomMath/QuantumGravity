import QG.Spectral.Calculus
import QG.Spectral.Continuous
import QG.ScalarModel.WordFit

/-! Complex-time flights and the maximal shifted energy-power domains. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Oscillator

open ScalarModel Spectral Recognition

variable {H : Hilbert}

private def flightSymbol (ζ : {z : ℂ // 0 ≤ z.re}) (e : ℝ) : ℂ :=
  Complex.exp (-ζ.val * (max 0 e : ℝ))

private theorem flightSymbol_norm_le (ζ : {z : ℂ // 0 ≤ z.re}) (e : ℝ) :
    ‖flightSymbol ζ e‖ ≤ 1 := by
  rw [flightSymbol, Complex.norm_exp, Real.exp_le_one_iff, Complex.mul_re]
  simp only [Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, Complex.neg_re]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ζ.property) (le_max_left _ _)

private theorem flightSymbol_continuous : Continuous (Function.uncurry flightSymbol) := by
  unfold flightSymbol Function.uncurry
  fun_prop

private theorem flightSymbol_bb (ζ : {z : ℂ // 0 ≤ z.re}) : IsBoundedBorel (flightSymbol ζ) :=
  ⟨(flightSymbol_continuous.uncurry_left ζ).measurable, 1, flightSymbol_norm_le ζ⟩

/-- The contractive flight at a complex time in the closed right half-plane. -/
def flight (E : Spectrum H) (ζ : {z : ℂ // 0 ≤ z.re}) : Op H :=
  E.bounded (flightSymbol ζ)

private theorem flight_opNorm_le (E : Spectrum H) (ζ : {z : ℂ // 0 ≤ z.re}) :
    ‖flight E ζ‖ ≤ 1 :=
  boundedNorm E (flightSymbol_bb ζ) zero_le_one (flightSymbol_norm_le ζ)

theorem flight_norm_le (E : Spectrum H) (ζ : {z : ℂ // 0 ≤ z.re}) (v : H.E) :
    ‖flight E ζ v‖ ≤ ‖v‖ :=
  ((flight E ζ).le_opNorm v).trans
    (by simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (flight_opNorm_le E ζ) (norm_nonneg v))

theorem continuous_flight (E : Spectrum H) :
    Continuous (fun a : {z : ℂ // 0 ≤ z.re} × H.E => flight E a.1 a.2) := by
  refine continuous_iff_continuousAt.mpr fun a => movingInput
    (fun b : {z : ℂ // 0 ≤ z.re} × H.E => flight_opNorm_le E b.1) (fun v => ?_)
    continuous_snd.continuousAt
  have hc := continuousBoundedOrbit E v flightSymbol_continuous zero_le_one flightSymbol_norm_le
  exact (hc.tendsto a.1).comp continuous_fst.continuousAt

private def powerSymbol (k : ℕ) (e : ℝ) : ℂ := ((1 + e) ^ k : ℝ)

private theorem powerSymbol_measurable (k : ℕ) : Measurable (powerSymbol k) := by
  unfold powerSymbol
  fun_prop

private theorem energy_power_eq (E : Spectrum H) (k : ℕ) :
    E.power (k : ℝ) = E.mult (powerSymbol k) := by
  simp only [Spectrum.power, Real.rpow_natCast]
  rfl

theorem flight_power (E : Spectrum H) (ζ : {z : ℂ // 0 ≤ z.re}) (k : ℕ) {v w : H.E}
    (h : Graph (E.power (k : ℝ)) v w) :
    Graph (E.power (k : ℝ)) (flight E ζ v) (flight E ζ w) := by
  rw [energy_power_eq] at h ⊢
  exact boundedPreserves (powerSymbol_measurable k) (flightSymbol_bb ζ) h

theorem energy_zero (E : Spectrum H) (x y : H.E) :
    Graph (E.power ((0 : ℕ) : ℝ)) x y ↔ y = x := by
  have h : powerSymbol 0 = 1 := by ext e; simp [powerSymbol]
  rw [energy_power_eq, h]
  exact ⟨fun hy => graphUnique hy (graphOne E x), fun he => he.symm ▸ graphOne E x⟩

theorem energy_mono {E : Spectrum H} (hp : E.nonnegative) {j k : ℕ}
    (hjk : j ≤ k) {x y : H.E} (h : Graph (E.power (k : ℝ)) x y) :
    ∃ z, Graph (E.power (j : ℝ)) x z ∧ ‖z‖ ≤ ‖y‖ := by
  rw [energy_power_eq] at h ⊢
  have hle : ∀ᵐ e ∂E.law x, ‖powerSymbol j e‖ ^ 2 ≤ ‖powerSymbol k e‖ ^ 2 := by
    filter_upwards [positiveAE hp x] with e he
    rw [powerSymbol, powerSymbol, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    gcongr
    exact le_add_of_nonneg_right he
  have hk := (E.domain _ (powerSymbol_measurable k) x).mp h.choose
  have hj : Integrable (fun e => ‖powerSymbol j e‖ ^ 2) (E.law x) :=
    hk.mono' ((powerSymbol_measurable j).norm.pow_const 2).aestronglyMeasurable
      (hle.mono fun e he => by simpa only [Real.norm_of_nonneg (sq_nonneg _)] using he)
  obtain ⟨z, hz⟩ := graphExists.mp ((E.domain _ (powerSymbol_measurable j) x).mpr hj)
  refine ⟨z, hz, (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_⟩
  rw [graphNorm E (powerSymbol_measurable j) hz, graphNorm E (powerSymbol_measurable k) h]
  exact integral_mono_ae hj hk hle

theorem energy_norm_le {E : Spectrum H} (hp : E.nonnegative) (k : ℕ) {x y : H.E}
    (h : Graph (E.power (k : ℝ)) x y) : ‖x‖ ≤ ‖y‖ := by
  obtain ⟨z, hz, hnorm⟩ := energy_mono hp (Nat.zero_le k) h
  rwa [(energy_zero E x z).mp hz] at hnorm

theorem energy_succ {E : Spectrum H} (hp : E.nonnegative) (k : ℕ) (x y : H.E) :
    Graph (E.power ((k+1 : ℕ) : ℝ)) x y ↔
      ∃ u, Graph E.operator x u ∧ Graph (E.power (k : ℝ)) (x + u) y := by
  have hmul : powerSymbol (k+1) = powerSymbol k * powerSymbol 1 := by
    funext e
    simp [powerSymbol, pow_succ]
  have hshift (u : H.E) : Graph (E.mult (powerSymbol 1)) x (x + u) ↔ Graph E.operator x u := by
    rw [add_comm x u]
    change Graph (E.mult (fun e : ℝ => (((1+e)^1 : ℝ) : ℂ))) x (u + x) ↔ _
    simpa only [pow_one, add_comm (1 : ℝ), one_smul] using shiftGraph E 1 x u
  constructor
  · intro h
    obtain ⟨v, hv, _⟩ := energy_mono hp (show 1 ≤ k+1 by omega) h
    let u := v - x
    have hu : x + u = v := by dsimp [u]; abel
    have hv' : Graph (E.mult (powerSymbol 1)) x v := by rwa [← energy_power_eq]
    refine ⟨u, (hshift u).mp (hu.symm ▸ hv'), ?_⟩
    rw [hu, energy_power_eq, graphProduct (powerSymbol_measurable 1) (powerSymbol_measurable k) hv',
      ← hmul, ← energy_power_eq]
    exact h
  · rintro ⟨u, hu, h⟩
    rw [energy_power_eq, hmul, ← graphProduct (powerSymbol_measurable 1) (powerSymbol_measurable k)
      ((hshift u).mpr hu), ← energy_power_eq]
    exact h

end QG.Oscillator
