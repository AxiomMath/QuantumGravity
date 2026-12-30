import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationRegisteredEnergy
import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationFractionalFlow
import QG.Scalar.Scattering.UpperClock.Calibration.CalibrationColourPowers

/-! The installed signed particle map preserves the shifted incident
graphs used by the slope and split response. -/

noncomputable section

open MeasureTheory Set
open scoped BigOperators

namespace QG.Scalar.Scattering.ParticleCalibration

open ScalarModel Boson Recognition QG.Spectral Canonical.RadialDelay
open QG.Scalar.Integration.RegisteredContinuation (WindowTests)
open QG.Scalar.Scattering.RadialRegistration (base)

private theorem shifted_power_of_homogeneous {H : Hilbert} (E : Spectrum H)
    (hE : E.nonnegative) (U : Unitary H H) {p C : ℝ} (hp : 0 ≤ p) (hC : 0 ≤ C)
    (hU : ∀ {v w}, Graph (E.mult (fun e => ((e^p : ℝ) : ℂ))) v w →
      ∃ z, Graph (E.mult (fun e => ((e^p : ℝ) : ℂ))) (U v) z ∧ ‖z‖ ≤ C * ‖w‖)
    {v y : H.E} (hy : Graph (E.power p) v y) :
    E.graphBound p (U v) ((2 : ℝ)^p * (1+C) * ‖y‖) := by
  let f : ℝ → ℂ := fun e => ((e^p : ℝ) : ℂ)
  have hf : Measurable f := by dsimp [f]; fun_prop
  have hDom : ∀ᵐ e ∂E.law v, ‖f e‖ ≤ 1 * ‖powerSymbol p e‖ := by
    filter_upwards [positiveAE hE v] with e he
    simp only [f, powerSymbol, Complex.norm_real, one_mul,
      Real.norm_of_nonneg (Real.rpow_nonneg he _),
      Real.norm_of_nonneg (Real.rpow_nonneg (show 0 ≤ 1+e by positivity) _)]
    exact Real.rpow_le_rpow he (le_add_of_nonneg_left zero_le_one) hp
  obtain ⟨w, hw, hwn⟩ := graphOfDomination hf (powerMeas p) hy zero_le_one hDom
  obtain ⟨z, hz, hzn⟩ := hU hw
  have hSum := graphAdd bbOne.1 hf (graphOne E (U v)) hz
  have h₂ : 0 ≤ (2 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
  have hDom' : ∀ᵐ e ∂E.law (U v),
      ‖powerSymbol p e‖ ≤ (2 : ℝ)^p * ‖((1 : ℝ → ℂ) + f) e‖ := by
    filter_upwards [positiveAE hE (U v)] with e he
    have hpe := Real.rpow_nonneg he p
    have h₁e : 0 ≤ 1+e := by positivity
    simp only [powerSymbol, f, Pi.add_apply, Pi.one_apply, ← Complex.ofReal_one,
      ← Complex.ofReal_add, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg h₁e p),
      Real.norm_of_nonneg (show 0 ≤ 1 + e^p by positivity)]
    rcases le_total e 1 with h | h
    · calc
        (1+e)^p ≤ (2 : ℝ)^p := Real.rpow_le_rpow h₁e (by linarith) hp
        _ ≤ _ := le_mul_of_one_le_right h₂ (by linarith)
    · calc
        (1+e)^p ≤ (2*e)^p := Real.rpow_le_rpow h₁e (by linarith) hp
        _ = (2 : ℝ)^p * e^p := Real.mul_rpow (by norm_num) he
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) h₂
  obtain ⟨q, hq, hqn⟩ := graphOfDomination (powerMeas p) (bbOne.1.add hf) hSum h₂ hDom'
  refine ⟨q, hq, hqn.trans ?_⟩
  have hvn := powerExpansive hE hp hy
  rw [one_mul] at hwn
  calc
    _ ≤ (2 : ℝ)^p * (‖U v‖ + ‖z‖) := mul_le_mul_of_nonneg_left (norm_add_le _ _) h₂
    _ ≤ (2 : ℝ)^p * (‖y‖ + C * ‖y‖) := by
      rw [U.norm_map]
      exact mul_le_mul_of_nonneg_left
        (add_le_add hvn (hzn.trans (mul_le_mul_of_nonneg_left hwn hC))) h₂
    _ = _ := by ring

/-- The same registered energy payment bounds the shifted graph of both
signed colours and both traversals of the actual particle factor.
Use `n = 2` at slope order and `n = 4` at total response order. -/
theorem einsteinParticle_registered_power (c : Constants) :
    ∃ C : ℝ → ℝ, (∀ cap, 0 ≤ cap → 0 ≤ C cap) ∧
      ∀ (L : ℕ → ℝ) (hL : ∀ j, 0 < L j),
        ∃ r₀ : ℕ → ℝ, (∀ j, 1 ≤ r₀ j) ∧
          ∀ (cap : ℝ), 0 ≤ cap → ∀ {W : Windows} {start : ℝ} {first : ℕ}
            (I : QG.Scalar.Integration.ScheduleInputs) (cost : ℕ → ℝ),
            WindowTests I (einsteinEnergyStageCost c r₀ cost) W first →
            ∀ (P : Calibration c W start cap first (einsteinTable c L hL))
              {n : ℕ}, 0 < n → ∀ {p : ℝ}, 0 ≤ p → p ≤ n →
              let E := (base c).F.energy
              let G := fun t : ℝ => (2 : ℝ)^p *
                (1 + Real.exp ((9 * C cap * 4^n) * |t|))
              (∀ i t {v y}, Graph (E.power p) v y →
                E.graphBound p ((P.colour i).run t v) (G t * ‖y‖)) ∧
              (∀ {v y}, Graph (E.power p) v y →
                E.graphBound p (P.particle.map v) (G c.hbar⁻¹ ^ 2 * ‖y‖) ∧
                E.graphBound p (P.particle.map.symm v) (G c.hbar⁻¹ ^ 2 * ‖y‖)) := by
  obtain ⟨C, hC, h⟩ := einsteinColour_registered_homogeneous c
  refine ⟨C, hC, fun L hL => ?_⟩
  obtain ⟨r₀, hr₀, hReg⟩ := h L hL
  refine ⟨r₀, hr₀, fun cap hcap W start first I cost hW P n hn p hp hpn => ?_⟩
  let E := (base c).F.energy
  let G := fun t : ℝ => (2 : ℝ)^p * (1 + Real.exp ((9 * C cap * 4^n) * |t|))
  have hG (t : ℝ) : 0 ≤ G t := by dsimp [G]; positivity
  have hNeg (t : ℝ) : G (-t) = G t := by simp [G]
  have hColour (i : ℕ) (t : ℝ) {v y : (base c).H.E} (hy : Graph (E.power p) v y) :
      E.graphBound p ((P.colour i).run t v) (G t * ‖y‖) := by
    let D := Real.exp ((9 * C cap * 4^n) * |t|)
    have hD : 1 ≤ D := by
      dsimp [D]
      have hC₀ := hC cap hcap
      exact Real.one_le_exp (by positivity)
    have hInt (v w : (base c).H.E) (hw : Graph (E.mult (fun e => ((e^n : ℝ) : ℂ))) v w) :
        ∃ z, Graph (E.mult (fun e => ((e^n : ℝ) : ℂ))) ((P.colour i).run t v) z ∧
          ‖z‖ ≤ D * ‖w‖ :=
      hReg cap hcap I cost hW P i hn t hw
    exact shifted_power_of_homogeneous E ((freeOrbit (base c).F c.quantum).positive) _ hp
      (zero_le_one.trans hD)
      (fun hw => P.colour_homogeneousEnergyRpow_of_integer i t hn hD hInt hp hpn hw) hy
  refine ⟨fun i t _ _ hy => hColour i t hy, ?_⟩
  intro v y hy
  let t := c.hbar⁻¹
  have hTwo (i j : ℕ) (s : ℝ) :
      E.graphBound p ((P.colour i).run s ((P.colour j).run s v)) (G s ^ 2 * ‖y‖) := by
    obtain ⟨z, hz, hzn⟩ := hColour j s hy
    obtain ⟨w, hw, hwn⟩ := hColour i s hz
    refine ⟨w, hw, hwn.trans ?_⟩
    calc
      _ ≤ G s * (G s * ‖y‖) := mul_le_mul_of_nonneg_left hzn (hG s)
      _ = _ := by ring
  rw [P.particle_eq]
  constructor
  · exact hTwo 1 0 t
  · change E.graphBound p (((P.colour 0).run t).symm (((P.colour 1).run t).symm v))
      (G t ^ 2 * ‖y‖)
    rw [Colour.symm, Colour.symm, ← hNeg t]
    exact hTwo 0 1 (-t)

end QG.Scalar.Scattering.ParticleCalibration
