import QG.Scalar.Fields.Newton.Evolution.HighSolvedArc

/-! Restriction of a signed physical orbit by freezing its outer dates. -/

noncomputable section

open Filter Set MeasureTheory
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Recognition Scattering Fields Radiation
open QG.Scalar.Integration.RegisteredContinuation (ChosenTrial)
open QG.Scalar.Laboratory (newtonSignedLabel newtonSignedValue)

set_option autoImplicit false
set_option synthInstance.maxSize 4096

/-- Freeze the orbit at the ends of the smaller closed interval. The
weighted label equation holds at every date in its open interior. -/
theorem orbit_unit_clamp {c : Constants} {A : CollisionData}
    (S : RadialRegistration.Selection c A)
    {bits : ℕ → ℕ} {ℓ : ℕ → ℝ} {C₀ : ℝ} (trial : ChosenTrial S.fit completedSectors bits ℓ C₀)
    {L R T : ℝ} {B : Finset ℕ} {x : Amp} {y z : ℝ → Amp} {grad : Amp → Amp}
    {hL : 0 < L} (h : HighSolvedArc S trial hL B x T y z grad) (hR : 0 ≤ R) (hRT : R ≤ T) :
    ∃ w : ℝ → Amp,
      (∀ s, |s| ≤ R → w s = y s) ∧
      (∀ s, ∃ q, |q| ≤ R ∧ w s = y q) ∧
      (∀ s, xNorm 2 (w s) ≤ Real.sqrt (c.mass*S.blocks.a)/4) ∧
      (∀ s, SmoothEnergy (w s) ∧ Amplitude (toAmp c (w s)) ∧
        L*xNorm 0 (w s)^2 ∈ Icc (31/32*(L*xNorm 0 (toEnergy c x)^2))
          (33/32*(L*xNorm 0 (toEnergy c x)^2))) ∧
      (Continuous (fun s => ampLp (toAmp c (w s))) ∧
        ∀ p, Continuous (fun s => ampLp (weightAmp (labelWeight p) (toAmp c (w s))))) ∧
      w 0 =ᵐ[volume] toEnergy c x ∧
      ∀ q, |q| < R → HighArcAt c L w
        (fun f => ∑ i ∈ B, newtonSignedValue S.design trial.stages f L i) q
        (newtonSignedLabel c (grad (z q) - z q)) := by
  let k (s : ℝ) := max (-R) (min R s)
  let w (s : ℝ) := z (k s)
  have hDate (s : ℝ) : |k s| ≤ R :=
    abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hFix (s : ℝ) (hs : |s| ≤ R) : k s = s := by
    obtain ⟨hLower, hUpper⟩ := abs_le.mp hs
    simp only [k, min_eq_right hUpper, max_eq_right hLower]
  have hEq (s : ℝ) (hs : |s| ≤ R) : w s = z s := by
    change z (k s) = z s
    rw [hFix s hs]
  have hContinuous : Continuous k := continuous_const.max (continuous_const.min continuous_id)
  refine ⟨w, fun s hs => (hEq s hs).trans (h.agree s (hs.trans hRT)),
    fun s => ⟨k s, hDate s, h.agree (k s) ((hDate s).trans hRT)⟩,
    fun s => (h.small (k s)).le, fun s => ⟨(h.labels (k s)).1, (h.labels (k s)).2, h.collar (k s)⟩,
    ⟨h.continuous.1.comp hContinuous, fun p => (h.continuous.2 p).comp hContinuous⟩,
    EventuallyEq.of_eq ((hEq 0 (by simpa only [abs_zero] using hR)).trans h.start), ?_⟩
  intro q hq
  obtain ⟨hAmplitude, hSymbol, hTime⟩ := h.equation q (hq.le.trans hRT)
  refine ⟨hAmplitude, ?_, ?_⟩
  · simpa only [hEq q hq.le] using hSymbol
  · rw [hEq q hq.le]
    refine hTime.congr_of_eventuallyEq ?_
    have hNear := abs_lt.mp hq
    filter_upwards [Ioo_mem_nhds hNear.1 hNear.2] with s hs
    have hs' : |s| ≤ R := abs_le.mpr ⟨hs.1.le, hs.2.le⟩
    simp only [broadLabel, hEq s hs']

end QG.Scalar.Dynamics.Einstein
