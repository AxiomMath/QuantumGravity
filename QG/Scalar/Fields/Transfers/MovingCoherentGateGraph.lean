import QG.Scalar.Fields.Transfers.MovingDividedGateFourier
import QG.Scalar.Fields.Transfers.MovingEnergyPhases
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

/-! Smooth gates on the normalized free energy in the moving coherent graph. -/

noncomputable section

open MeasureTheory
open scoped FourierTransform SchwartzMap Real ContDiff

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral

variable {H : Hilbert}

open private schwartz_phase_moment schwartz_wave_inversion
  from QG.Scalar.Fields.Transfers.MovingDividedGateFourier

private theorem moving_coherent_smooth_gate_graph_of_phase (A E : Spectrum H)
    (hE : E.nonnegative) (D₀ : ℝ → Unitary H H) (m : ℕ)
    {K : ℝ} (hK : 0 < K)
    (hP : ∀ ε ∈ Set.Ioc (0 : ℝ) 1, ∀ (t : ℝ) {v z : H.E},
      Graph (E.power m) v z →
        E.graphBound m ((D₀ ε).symm (A.bounded (wave (t*ε^2)) (D₀ ε v)))
          (K^m * (1 + |t|)^(2*m) * ‖z‖))
    {χ : ℝ → ℂ} (hχ : ContDiff ℝ ∞ χ) (hs : HasCompactSupport χ) :
    ∃ C ≥ (0 : ℝ), ∀ ε ∈ Set.Ioc (0 : ℝ) 1, ∀ β : ℝ, ∀ {v z : H.E},
      Graph (E.power m) v z →
        E.graphBound m ((D₀ ε).symm (A.bounded (fun t => χ (β*(ε^2*t))) (D₀ ε v)))
          (C * (1 + |β|)^(2*m) * ‖z‖) := by
  let φ := hs.toSchwartzMap hχ
  let b := 𝓕 φ
  let M (t : ℝ) := ‖b t‖ * (1 + |(2*π)*t|)^(2*m)
  have hM : Integrable M volume := schwartz_phase_moment b (2*m) (2*π)
  refine ⟨(K^m) * (∫ t, M t), by
    apply mul_nonneg (pow_nonneg hK.le _)
    exact integral_nonneg (fun t => by dsimp [M]; positivity), ?_⟩
  intro ε hε β v z hz
  let D := D₀ ε
  let q (t : ℝ) := β * (ε^2*t)
  let Kβ := K^m * (1 + |β|)^(2*m)
  let τ (t : ℝ) := (2*π)*t
  have hq : Measurable q := measurable_const.mul (measurable_const.mul measurable_id)
  have hτ : Measurable τ := measurable_const.mul measurable_id
  have hB : IsBoundedBorel (χ ∘ q) := by
    obtain ⟨A,hA⟩ := hχ.continuous.bounded_above_of_compact_support hs
    exact ⟨hχ.continuous.measurable.comp hq, A, fun t => hA _⟩
  have hF (e : ℝ) : χ e = ∫ t, b t * Recognition.wave (τ t) e :=
    schwartz_wave_inversion φ e
  change E.graphBound m (D.symm (A.bounded (χ ∘ q) (D v))) _
  have hi : Integrable (fun t => ‖b t‖ * (Kβ * (1 + |(2*π)*t|)^(2*m) * ‖z‖)) volume := by
    convert (hM.const_mul Kβ).mul_const ‖z‖ using 1
    funext t
    dsimp [M]
    ring
  have hPh (t : ℝ) :
      E.graphBound m (D.symm (A.bounded (Recognition.wave (τ t) ∘ q) (D v)))
        (Kβ * (1 + |(2*π)*t|)^(2*m) * ‖z‖) := by
    have hw : Recognition.wave (τ t) ∘ q = Recognition.wave ((τ t * β) * ε^2) := by
      funext e
      simp only [Function.comp_apply, Recognition.wave, q, mul_assoc]
    rw [hw]
    obtain ⟨u, hu, hUn⟩ := hP ε hε (τ t * β) hz
    refine ⟨u, hu, hUn.trans ?_⟩
    have hc : 1 + |τ t * β| ≤ (1 + |β|) * (1 + |τ t|) := by
      rw [abs_mul]
      nlinarith [abs_nonneg β, abs_nonneg (τ t)]
    have hp := pow_le_pow_left₀ (by positivity : 0 ≤ 1 + |τ t * β|) hc (2*m)
    rw [mul_pow] at hp
    dsimp [Kβ]
    simpa only [mul_assoc, τ] using
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (pow_nonneg hK.le m)) (norm_nonneg z))
  obtain ⟨u,hu,hn⟩ := moving_spectral_fourier_weight_graph A E hE D
    (Nat.cast_nonneg m) hq hτ (b.integrable (μ := volume)) hB hF hi hPh
  refine ⟨u,hu,?_⟩
  have hCost : (∫ t, ‖b t‖ * (Kβ * (1 + |(2*π)*t|)^(2*m) * ‖z‖)) =
      (Kβ * ∫ t, M t) * ‖z‖ := by
    rw [← integral_const_mul (μ := volume) Kβ M,
      ← integral_mul_const (μ := volume) ‖z‖ (fun t => Kβ * M t)]
    apply integral_congr_ae
    exact ae_of_all _ fun t => by dsimp [M]; ring
  rw [hCost] at hn
  exact hn.trans_eq (by dsimp only [Kβ]; ring)

/-- Smooth functions of an additive measured energy preserve the
ordinary moving free-energy graphs. The measured energy uses its
real one-particle weight on every occupied slot. -/
theorem moving_coherent_smooth_additive_gate_graph {h : ℝ} (S : Sectors H) (hh : 0 < h)
    (m : ℕ) {w : Space3 → ℝ} (hw : Measurable w) {f : Amp}
    (hf : ∀ (p : ℕ) (j : Option ℕ), Amplitude
      (weightAmp (fun k => (h * ‖k‖)^p * (j.elim (fun _ => 1) labelWeight) k) f))
    (hfw : ∀ (p : ℕ) (j : Option ℕ), Amplitude
      (weightAmp w (weightAmp
        (fun k => (h * ‖k‖)^p * (j.elim (fun _ => 1) labelWeight) k) f)))
    {χ : ℝ → ℂ} (hχ : ContDiff ℝ ∞ χ) (hs : HasCompactSupport χ) :
    ∃ C ≥ (0 : ℝ), ∀ ε ∈ Set.Ioc (0 : ℝ) 1, ∀ β : ℝ, ∀ {v z : H.E},
      let E := (S.fock h).energy
      let A := (sharpAdditiveObservable w hw).spectral S
      let D := S.displacement (ε⁻¹ • f)
      Graph (E.power m) v z →
        E.graphBound m (D.symm (A.bounded (fun t => χ (β * (ε^2*t))) (D v))) (C * (1 + |β|)^(2*m) * ‖z‖) := by
  let A := (sharpAdditiveObservable w hw).spectral S
  obtain ⟨K,hK,hP⟩ := moving_coherent_diagonal_phase_graph S hh m A hw
    (fun t _ hg v => sharpAdditiveObservable_phase_covariance S hw t hg v)
    (fun t {_ _} hz => sharpAdditiveObservable_phase_preserves_graph S hw t m hz) hf hfw
  exact moving_coherent_smooth_gate_graph_of_phase A (S.fock h).energy
    (S.energyScale hh).nonnegative (fun ε => S.displacement (ε⁻¹ • f)) m hK hP hχ hs

/-- Each smooth compact gate of the normalized energy preserves every shifted
free-energy graph in the ordinary moving coherent frame. The constant is
independent of the occupation and of the positive inverse scale at most one. -/
theorem moving_coherent_smooth_gate_graph {h : ℝ} (S : Sectors H) (hh : 0 < h)
    (m : ℕ) {f : Amp}
    (hf : ∀ (p : ℕ) (j : Option ℕ), Amplitude
      (weightAmp (fun k => (h * ‖k‖)^p * (j.elim (fun _ => 1) labelWeight) k) f))
    {χ : ℝ → ℂ} (hχ : ContDiff ℝ ∞ χ) (hs : HasCompactSupport χ) :
    ∃ C ≥ (0 : ℝ), ∀ ε ∈ Set.Ioc (0 : ℝ) 1, ∀ β : ℝ, ∀ {v z : H.E},
      let E := (S.fock h).energy
      let D := S.displacement (ε⁻¹ • f)
      Graph (E.power m) v z →
        E.graphBound m (D.symm (E.bounded (fun t => χ (β * (ε^2*t))) (D v))) (C * (1 + |β|)^(2*m) * ‖z‖) := by
  obtain ⟨K,hK,hP⟩ := moving_coherent_energy_phase_graph S hh m hf
  exact moving_coherent_smooth_gate_graph_of_phase (S.fock h).energy (S.fock h).energy
    (S.energyScale hh).nonnegative (fun ε => S.displacement (ε⁻¹ • f)) m hK hP hχ hs

end QG.Scalar.Fields
