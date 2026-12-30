import QG.Scalar.Measurements.Stations.Writing.StationRimField

/-! Strong convergence of saturated Stone multipliers at a fixed rim scale. -/

noncomputable section

open Filter MeasureTheory
open scoped FourierTransform Topology

namespace QG.Scalar.Fields

open QG.ScalarModel QG.Boson QG.Recognition
open QG.Scalar.Measurements.Stations (stationRimField stationRimFourier)
open private rimSymbol from QG.Scalar.Measurements.Stations.Writing.StationRimCost
open private schwartzBB from QG.Scalar.Measurements.Survey.Apparatus.NativePilotClipForm

set_option autoImplicit false

/-- Convergence of the conjugated Weyl actions on a fixed vector gives
convergence of the saturated generators and their squares on that vector. -/
theorem flight_rim_sequence {c : Constants} {x : Realized c}
    (D : Canonical.PilotSettings.Design) (w : Field x) {d : ℝ} (hd : 1 ≤ d)
    {f g : ℕ → Amp} (hf : ∀ n, Amplitude (f n)) (hg : ∀ n, Amplitude (g n))
    (U : ℕ → Unitary x.H x.H) (v : x.H.E)
    (h : ∀ t : ℝ, Tendsto (fun n =>
      pullOp (U n) (unitaryOp (w.W (t • f n))) v - x.F.D (t • g n) v) atTop (𝓝 0)) :
    let X := fun n => pullOp (U n)
      ((w.Φ (f n)).bounded (fun r => ↑(d * D.saturation (r/d))))
    let Y := fun n => stationRimField D w d (g n)
    Tendsto (fun n => X n v - Y n v) atTop (𝓝 0) ∧
      Tendsto (fun n => (X n ^ 2) v - (Y n ^ 2) v) atTop (𝓝 0) := by
  have hLimit (s : SchwartzMap ℝ ℂ) :
      Tendsto (fun n =>
        pullOp (U n) ((w.Φ (f n)).bounded (fun r => (d : ℂ) * s (r / d))) v -
          (w.freeΦ (g n)).bounded (fun r => (d : ℂ) * s (r / d)) v) atTop (𝓝 0) := by
    let τ (ξ : ℝ) := 2 * Real.pi * ξ / d
    let p (n : ℕ) (ξ : ℝ) := (𝓕 s) ξ • w.W (τ ξ • f n) (U n v)
    let q (n : ℕ) (ξ : ℝ) : x.H.E := (𝓕 s) ξ • x.F.D (τ ξ • g n) v
    let a (n : ℕ) (ξ : ℝ) := (U n).symm (p n ξ)
    have hPhysical (n : ℕ) := stationRimFourier (w.physical (f n) (hf n)) s
      (zero_lt_one.trans_le hd) (U n v)
    have hOrdinary (n : ℕ) := stationRimFourier (w.ordinary (g n) (hg n)) s
      (zero_lt_one.trans_le hd) v
    have ha (n : ℕ) : Integrable (a n) := (unitaryOp (U n).symm).integrable_comp (hPhysical n).1
    have hIntegral : Tendsto (fun n => ∫ ξ, (a n ξ - q n ξ)) atTop (𝓝 0) := by
      rw [← integral_zero ℝ x.H.E]
      refine tendsto_integral_filter_of_dominated_convergence
        (fun ξ => ‖(𝓕 s) ξ‖ * (‖v‖ + ‖v‖))
        (Eventually.of_forall fun n => ((ha n).sub (hOrdinary n).1).aestronglyMeasurable)
        (Eventually.of_forall fun n => ae_of_all _ fun ξ => ?_)
        ((𝓕 s).integrable.norm.mul_const (‖v‖ + ‖v‖))
        (ae_of_all _ fun ξ => ?_)
      · calc
          ‖a n ξ - q n ξ‖ ≤ ‖a n ξ‖ + ‖q n ξ‖ := norm_sub_le _ _
          _ = _ := by
            simp only [a, p, q, LinearIsometryEquiv.norm_map, norm_smul, mul_add]
      · have hPoint : Tendsto (fun n =>
            (U n).symm (w.W (τ ξ • f n) (U n v)) - x.F.D (τ ξ • g n) v)
            atTop (𝓝 0) := h (τ ξ)
        have hScaled : Tendsto (fun n => (𝓕 s) ξ •
            ((U n).symm (w.W (τ ξ • f n) (U n v)) - x.F.D (τ ξ • g n) v))
            atTop (𝓝 ((𝓕 s) ξ • (0 : x.H.E))) :=
          (tendsto_const_nhds (x := (𝓕 s) ξ)).smul hPoint
        rw [smul_zero] at hScaled
        apply hScaled.congr
        intro n
        simp only [a, p, q, map_smul, smul_sub]
    have hFormula (n : ℕ) :
        pullOp (U n) ((w.Φ (f n)).bounded (fun r => (d : ℂ) * s (r / d))) v -
          (w.freeΦ (g n)).bounded (fun r => (d : ℂ) * s (r / d)) v =
            (d : ℂ) • ∫ ξ, (a n ξ - q n ξ) := by
      change unitaryOp (U n).symm
          ((w.Φ (f n)).bounded (fun r => (d : ℂ) * s (r / d)) (U n v)) -
          (w.freeΦ (g n)).bounded (fun r => (d : ℂ) * s (r / d)) v = _
      rw [(hPhysical n).2, (hOrdinary n).2, map_smul,
        ← (unitaryOp (U n).symm).integral_comp_comm (hPhysical n).1,
        integral_sub (ha n) (hOrdinary n).1, smul_sub]
      rfl
    simpa only [smul_zero] using
      ((tendsto_const_nhds (x := (d : ℂ))).smul hIntegral).congr (fun n => (hFormula n).symm)
  let s := rimSymbol D
  let φ (r : ℝ) : ℂ := (d : ℂ) * s (r / d)
  have hSymbol : (fun r => (↑(d * D.saturation (r / d)) : ℂ)) = φ := by
    funext r
    rw [Complex.ofReal_mul]
    rfl
  let s₂ : SchwartzMap ℝ ℂ :=
    (d : ℂ) • SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) s s
  have hSquared : (fun r => (d : ℂ) * s₂ (r / d)) = φ * φ := by
    funext r
    change (d : ℂ) * ((d : ℂ) * (s (r / d) * s (r / d))) =
      ((d : ℂ) * s (r / d)) * ((d : ℂ) * s (r / d))
    ring
  have hBB : IsBoundedBorel φ := by
    obtain ⟨hm, C, hC⟩ := schwartzBB s
    refine ⟨measurable_const.mul (hm.comp (measurable_id.div_const d)), ‖(d : ℂ)‖ * C, fun r => ?_⟩
    exact (norm_mul _ _).le.trans (mul_le_mul_of_nonneg_left (hC (r / d)) (norm_nonneg _))
  have hSquare (A : Spectrum x.H) :
      (A.bounded φ) ^ 2 = A.bounded (fun r => (d : ℂ) * s₂ (r / d)) := by
    rw [hSquared, pow_two]
    ext z : 1
    exact boundedMul A hBB hBB z
  have hPullSquare (V : Unitary x.H x.H) (B : Op x.H) :
      pullOp V B ^ 2 = pullOp V (B ^ 2) := by
    rw [pow_two, pow_two]
    ext z : 1
    change V.symm (B (V (V.symm (B (V z))))) = V.symm (B (B (V z)))
    rw [V.apply_symm_apply]
  dsimp only [stationRimField]
  rw [hSymbol]
  exact ⟨hLimit s, by simp only [hPullSquare, hSquare]; exact hLimit s₂⟩

end QG.Scalar.Fields
