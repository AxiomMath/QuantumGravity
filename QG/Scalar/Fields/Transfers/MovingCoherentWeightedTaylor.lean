import QG.Scalar.Fields.Transfers.MovingEnergyTaylorColumns
import QG.Scalar.Fields.Transfers.MovingSpectralCubicGraph
import QG.Scalar.Fields.Transfers.MovingEnergyPhases

/-! Quadratic expansion of the normalized free-energy gate in the moving
coherent frame, with a cubic remainder in every shifted energy graph. -/

noncomputable section

open Set
open scoped ContDiff

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral

variable {H : Hilbert}

set_option maxHeartbeats 1800000 in
/-- The compact smooth free-energy gate admits a quadratic expansion in
every comoving output graph. The inverse scale is uniform across all
occupations. Three additional energy orders pay for the cubic remainder. -/
theorem moving_coherent_weighted_taylor {h : ℝ} (S : Sectors H) (hh : 0 < h)
    (m : ℕ) {f : Amp}
    (hf : ∀ (p : ℕ) (j : Option ℕ), Amplitude
      (weightAmp (fun k => (h * ‖k‖)^p * (j.elim (fun _ => 1) labelWeight) k) f))
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hs : HasCompactSupport χ) :
    ∃ C ≥ (0 : ℝ), ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ β : ℝ, ∀ {v z : H.E},
      let E := (S.fock h).energy
      let D := S.displacement (ε⁻¹ • f)
      let a := β * (pairAmp f (weightAmp (fun k => h * ‖k‖) f)).re
      let q (t : ℝ) := β * (ε^2*t)
      let d (t : ℝ) := ((q t-a : ℝ) : ℂ)
      Graph (E.power ((m : ℝ)+3)) v z →
      ∃ u₁ u₂,
        Graph (E.mult d) (D v) (D u₁) ∧ Graph (E.mult (d^2)) (D v) (D u₂) ∧
        E.graphBound m
          (D.symm (E.bounded (fun t => (χ (q t) : ℂ)) (D v)) -
            ((χ a : ℂ) • v + ((deriv χ a : ℝ) : ℂ) • u₁ +
              ((iteratedDeriv 2 χ a / 2 : ℝ) : ℂ) • u₂))
          (C * (1 + |β|)^(2*m) * |β|^3 * ε^3 * ‖z‖) := by
  let freqWeight (k : Space3) := h*‖k‖
  have hf₀ : Amplitude f := by
    have he : weightAmp (fun _ => 1) f = f := by funext k i; simp [weightAmp]
    rw [← he]
    simpa only [pow_zero, Option.elim_none, one_mul] using hf 0 none
  have hf₁ : Amplitude (weightAmp (labelWeight 1) f) := by
    simpa using hf 0 (some 1)
  have hω : Amplitude (weightAmp freqWeight f) := by simpa [freqWeight] using hf 1 none
  have hw (j : ℕ) : weightAmp freqWeight (weightAmp (labelWeight j) f) =
      weightAmp (fun k => freqWeight k * labelWeight j k) f := by
    funext k i
    simp [weightAmp, mul_assoc]
  have hg (j : ℕ) : Amplitude (weightAmp (labelWeight (j+1)) (Complex.I • weightAmp freqWeight f)) := by
    have he : weightAmp (labelWeight (j+1)) (Complex.I • weightAmp freqWeight f) =
        Complex.I • weightAmp (fun k => freqWeight k * labelWeight (j+1) k) f := by
      funext k i
      simp only [weightAmp, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]
      ring
    rw [he]
    exact amplitude_smul _ (by simpa [freqWeight] using hf 1 (some (j+1)))
  have hω₁ : Amplitude (weightAmp freqWeight (weightAmp (labelWeight 1) f)) := by
    rw [hw]
    simpa [freqWeight] using hf 1 (some 1)
  obtain ⟨_,_,C₃,_,_,hC₃,hCols⟩ := moving_coherent_energy_columns S hh hf₀ hf₁ hω hω₁ m hg
  obtain ⟨K,hK,hPhase⟩ := moving_coherent_energy_phase_graph S hh m hf
  obtain ⟨M,hM,hCubic⟩ := moving_spectral_cubic_graph hχ hs m
  refine ⟨K^m*M*C₃, by positivity, ?_⟩
  intro ε hε β v z
  dsimp only
  intro hz
  let E := (S.fock h).energy
  let D := S.displacement (ε⁻¹ • f)
  let a₀ := (pairAmp f (weightAmp freqWeight f)).re
  let a := β * a₀
  let d₀ (t : ℝ) := ((ε^2*t-a₀ : ℝ) : ℂ)
  let Kβ := K^m * (1 + |β|)^(2*m)
  let q (t : ℝ) := β * (ε^2*t)
  let d (t : ℝ) := ((q t-a : ℝ) : ℂ)
  have hq : Measurable q := measurable_const.mul (measurable_const.mul measurable_id)
  obtain ⟨w₁,w₂,w₃,hw₁,hw₂,hw₃,_,_,y₃,hy₃,hN₃⟩ := hCols ε hε hz
  let u₁ := (β : ℂ) • w₁
  let u₂ := (β : ℂ)^2 • w₂
  let u₃ := (β : ℂ)^3 • w₃
  let z₃ := (β : ℂ)^3 • y₃
  have hd₀ : Measurable d₀ := ((measurable_const.mul measurable_id).sub_const _).complex_ofReal
  have hScale (n : ℕ) :
      (β : ℂ)^n • d₀^n = d^n := by
    funext t
    change (β : ℂ)^n * (d₀ t)^n = (d t)^n
    rw [← mul_pow]
    congr 1
    dsimp [d₀,d,q,a]
    push_cast
    ring
  change Graph (E.mult d₀) (D v) (D w₁) at hw₁
  change Graph (E.mult (d₀^2)) (D v) (D w₂) at hw₂
  change Graph (E.mult (d₀^3)) (D v) (D w₃) at hw₃
  have hu₁ : Graph (E.mult d) (D v) (D u₁) := by
    have he : (β : ℂ) • d₀ = d := by simpa only [pow_one] using hScale 1
    simpa only [← map_smul, u₁, he] using graphSmul hd₀ hw₁ (β : ℂ)
  have hu₂ : Graph (E.mult (d^2)) (D v) (D u₂) := by
    have he := graphSmul (f := d₀^2) (hd₀.pow_const 2) hw₂ ((β : ℂ)^2)
    rw [hScale 2, ← map_smul] at he
    exact he
  have hu₃ : Graph (E.mult (d^3)) (D v) (D u₃) := by
    have he := graphSmul (f := d₀^3) (hd₀.pow_const 3) hw₃ ((β : ℂ)^3)
    rw [hScale 3, ← map_smul] at he
    exact he
  have hz₃ : Graph (E.power m) u₃ z₃ :=
    graphMem.mpr ((E.power m).graph.smul_mem ((β : ℂ)^3) (graphMem.mp hy₃))
  have hz₃N : ‖z₃‖ ≤ |β|^3 * (C₃ * ε^3 * ‖z‖) := by
    change ‖(β : ℂ)^3 • y₃‖ ≤ _
    rw [norm_smul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hN₃ (by positivity)
  have hKβ : 0 ≤ Kβ := by dsimp [Kβ]; positivity
  have hPh (t : ℝ) :
      E.graphBound m (D.symm (E.bounded (wave t ∘ q) (D u₃)))
        (Kβ * ‖z₃‖ * (1 + |t|)^(2*m)) := by
    have he : wave t ∘ q = wave ((t * β) * ε^2) := by
      funext x
      simp only [Function.comp_apply, wave, q, mul_assoc]
    rw [he]
    obtain ⟨u, hu, hUn⟩ := hPhase ε hε (t*β) hz₃
    refine ⟨u, hu, hUn.trans ?_⟩
    have hc : 1 + |t*β| ≤ (1 + |β|) * (1 + |t|) := by
      rw [abs_mul]
      nlinarith [abs_nonneg β, abs_nonneg t]
    have hp := pow_le_pow_left₀ (by positivity : 0 ≤ 1 + |t*β|) hc (2*m)
    rw [mul_pow] at hp
    calc
      _ ≤ K^m * ((1+|β|)^(2*m) * (1+|t|)^(2*m)) * ‖z₃‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (pow_nonneg hK.le m)) (norm_nonneg z₃)
      _ = _ := by dsimp only [Kβ]; ring
  obtain ⟨y,hy,hyN⟩ := hCubic E E (S.energyScale hh).nonnegative D a hq
    (mul_nonneg hKβ (norm_nonneg z₃)) hu₁ hu₂ hu₃ hPh
  refine ⟨u₁,u₂,hu₁,hu₂,y,hy,hyN.trans ?_⟩
  calc
    _ ≤ Kβ * (|β|^3 * (C₃ * ε^3 * ‖z‖)) * M :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hz₃N hKβ) hM
    _ = _ := by dsimp only [Kβ]; ring

end QG.Scalar.Fields
