import QG.Scalar.Integration.Propagation.RegisteredAdditivePower
import QG.Spectral.Core

/-! The displaced coordinate powers on the full incident energy graph. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Recognition Boson QG.Spectral

set_option autoImplicit false

private theorem energy_band_mem_movingCore {H : Hilbert} (E : Spectrum H) (m : ℕ)
    (v : H.E) : E.P (band freq m) v ∈ movingEnergyCore E := by
  apply (Submodule.mem_iInf _).mpr
  intro p
  have hBand := bandMeas freqMeas m
  let g := powerSymbol (p : ℝ)
  have hg : Measurable g := powerMeas p
  have hBound : IsBoundedBorel (g * ind (band freq m)) := by
    refine ⟨hg.mul (indBB hBand).1, (1 + (m : ℝ))^p, fun e => ?_⟩
    by_cases he : e ∈ band freq m
    · have he' : |e| ≤ (m : ℝ) := by
        simpa only [freq, Complex.norm_real, Real.norm_eq_abs] using
          (show ‖freq e‖ ≤ (m : ℝ) from he)
      have hAbs : |1 + e| ≤ 1 + (m : ℝ) :=
        (abs_add_le _ _).trans (by simpa using add_le_add_left he' 1)
      simp only [Pi.mul_apply, ind, Set.indicator_of_mem he, Pi.one_apply, mul_one, g,
        powerSymbol, Complex.norm_real, Real.norm_eq_abs, Real.rpow_natCast, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg (1 + e)) hAbs p
    · simp [ind, he]
      positivity
  apply graphExists.mpr
  rw [← boundedInd E hBand]
  exact ⟨_, (graphProduct (indBB hBand).1 hg (graphBounded E (indBB hBand) v)).mpr
    (graphBounded E hBound v)⟩

private theorem movingEnergyCore_isGraphCore {H : Hilbert} (E : Spectrum H) (p : ℝ) :
    IsGraphCore (E.power p) (movingEnergyCore E : Set H.E) := by
  intro v z
  constructor
  · intro h
    apply isClosed_closure.mem_of_tendsto
      ((bandLimit E freqMeas v).prodMk_nhds (bandLimit E freqMeas z))
    exact Eventually.of_forall fun m => subset_closure
      ⟨energy_band_mem_movingCore E m v, projectionGraph (bandMeas freqMeas m) (powerMeas p) h⟩
  · exact fun h => graphMem.mpr
      (closure_minimal (t := ((E.power p).graph : Set (H.E × H.E)))
        (fun _ hp => graphMem.mp hp.2) (powerClosed E p) h)

/-- A displaced coordinate power has the normalized additive bound on the
whole incident energy-power domain, uniformly in the coordinate and scale. -/
theorem newton_coordinate_graph {c : Constants} {H : Hilbert} (S : Sectors H) (n : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ j : Fin 3, ∀ {L : ℝ}, 1 ≤ L →
      ∀ {f : Amp}, Amplitude f → (∀ l, Amplitude (weightAmp (labelWeight l) f)) →
      ∀ {v z : H.E}, Graph ((S.fock c.hbar).energy.power n) v z →
      let w := fun k : Space3 => c.hbar * k j
      let a := (pairAmp f (weightAmp w f)).re
      let A := (Fields.sharpAdditiveObservable w (by unfold w; fun_prop)).spectral S
      ∃ u, Graph (A.mult (fun t => ((t / L - L * a : ℝ) : ℂ)^n))
          (S.displacement (L • f) v) u ∧
        ‖u‖ ≤ (1 + C * normAmp (weightAmp (labelWeight (n + 1)) f))^n * ‖z‖ := by
  obtain ⟨C, hC, hAdd⟩ := QG.Scalar.Integration.RegisteredQuiet.additive_power (c := c) S
    (κ := 1) zero_le_one n
  refine ⟨C, hC, ?_⟩
  intro j L hL f hf hfW v z hz w a A
  have hw : Measurable w := by unfold w; fun_prop
  have hW (k : Space3) : |w k| ≤ 1 * (c.hbar * ‖k‖) := by
    rw [show w k = c.hbar * k j from rfl, abs_mul, abs_of_nonneg c.quantum.le, one_mul]
    exact mul_le_mul_of_nonneg_left ((Real.norm_eq_abs _).symm.le.trans (PiLp.norm_apply_le k j))
      c.quantum.le
  let g : ℝ → ℂ := fun t => ((t / L - L * a : ℝ) : ℂ)^n
  have hg : Measurable g := by unfold g; fun_prop
  have hCost : 0 ≤ (1 + C * normAmp (weightAmp (labelWeight (n + 1)) f))^n :=
    pow_nonneg (add_nonneg zero_le_one (mul_nonneg hC (Real.sqrt_nonneg _))) n
  apply extendGraphBound (movingEnergyCore_isGraphCore (S.fock c.hbar).energy n)
    (multClosed A hg) (unitaryOp (S.displacement (L • f))) hCost ?_ hz
  intro x hx y hy
  exact hAdd hw hW hL hf hfW hx hy

end QG.Scalar.Fields
