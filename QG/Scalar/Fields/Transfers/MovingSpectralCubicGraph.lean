import QG.Scalar.Fields.Transfers.MovingDividedGateFourier

/-! Transfer the divided Taylor multiplier through the graph of the
third actual centered spectral column. -/

noncomputable section

open MeasureTheory
open scoped ContDiff Real

namespace QG.Scalar.Fields

open ScalarModel QG.Spectral Recognition

variable {H : Hilbert}

set_option maxHeartbeats 1000000 in
/-- An exact third centered spectral column suffices for the quadratic
smooth-multiplier estimate on another spectral energy graph. The
phase bound is required only on that third column. -/
theorem moving_spectral_cubic_graph {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hSupp : HasCompactSupport χ) (m : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ (A E : Spectrum H) (_hE : E.nonnegative) (D : Unitary H H)
      (a : ℝ) {q : ℝ → ℝ} (_hq : Measurable q)
      {v u₁ u₂ u₃ : H.E} {P : ℝ} (_hP : 0 ≤ P),
      let d (t : ℝ) := ((q t-a : ℝ) : ℂ)
      Graph (A.mult d) (D v) (D u₁) →
      Graph (A.mult (d^2)) (D v) (D u₂) →
      Graph (A.mult (d^3)) (D v) (D u₃) →
      (∀ t, E.graphBound m (D.symm (A.bounded (wave t ∘ q) (D u₃)))
        (P * (1 + |t|)^(2*m))) →
      E.graphBound m
        (D.symm (A.bounded (fun t => (χ (q t) : ℂ)) (D v)) -
          ((χ a : ℂ) • v + ((deriv χ a : ℝ) : ℂ) • u₁ +
            ((iteratedDeriv 2 χ a / 2 : ℝ) : ℂ) • u₂))
        (P * C) := by
  obtain ⟨C,hC,hR⟩ := moving_gate_divided_fourier hχ hSupp (2*m)
  refine ⟨C,hC,fun A E hE D a q hq v u₁ u₂ u₃ P hP => ?_⟩
  dsimp only
  intro h₁ h₂ h₃ hPhase
  obtain ⟨R,b,hRb,hb,hMi,hMass,hF,hRt⟩ := hR a
  let τ (p : ℝ × ℝ) := (2*π)*p.2*p.1
  have hτ : Measurable τ := by unfold τ; fun_prop
  let d (t : ℝ) := ((q t-a : ℝ) : ℂ)
  have hd : Measurable d := (hq.sub_const _).complex_ofReal
  let g (t : ℝ) := (χ (q t) : ℂ)
  let p (t : ℝ) := (χ a : ℂ) + ((deriv χ a : ℝ) : ℂ) * d t +
    ((iteratedDeriv 2 χ a / 2 : ℝ) : ℂ) * d t^2
  let pol := (χ a : ℂ) • v + ((deriv χ a : ℝ) : ℂ) • u₁ +
    ((iteratedDeriv 2 χ a / 2 : ℝ) : ℂ) • u₂
  have hg : IsBoundedBorel g := by
    obtain ⟨B,hB⟩ := hχ.continuous.bounded_above_of_compact_support hSupp
    exact ⟨(hχ.continuous.measurable.comp hq).complex_ofReal,B,fun t =>
      by simpa only [g,Complex.norm_real] using hB (q t)⟩
  have hRq : IsBoundedBorel (R ∘ q) :=
    ⟨hRb.1.comp hq,hRb.2.choose,fun t => hRb.2.choose_spec (q t)⟩
  have hp : Graph (A.mult p) (D v) (D pol) := by
    dsimp only [pol]
    simp only [map_add, map_smul]
    have h := graphAdd (A := A) (v := D v) measurable_const
      (measurable_const.mul hd) (graphConst A (D v) (χ a : ℂ))
      (graphSmul hd h₁ ((deriv χ a : ℝ) : ℂ))
    exact graphAdd (A := A) (v := D v) (measurable_const.add (measurable_const.mul hd))
      (measurable_const.mul (hd.pow_const 2)) h
      (graphSmul (hd.pow_const 2) h₂ ((iteratedDeriv 2 χ a / 2 : ℝ) : ℂ))
  have hres : Graph (A.mult (g-p)) (D v) (A.bounded (R ∘ q) (D u₃)) := by
    have he : (R ∘ q) * d^3 = g-p := by funext t; exact hRt (q t)
    rw [← he]
    exact boundedAfterGraph (hd.pow_const 3) hRq h₃
  have hpM : Measurable p := (measurable_const.add (measurable_const.mul hd)).add
    (measurable_const.mul (hd.pow_const 2))
  have h := graphAdd (A := A) (v := D v) (hg.1.sub hpM) hpM hres hp
  rw [sub_add_cancel g p] at h
  have hEq : D.symm (A.bounded g (D v)) - pol = D.symm (A.bounded (R ∘ q) (D u₃)) := by
    rw [graphUnique (graphBounded A hg (D v)) h, map_add, D.symm_apply_apply, add_sub_cancel_right]
  have hi : Integrable (fun p => ‖b p‖ * (P * (1 + |τ p|)^(2*m))) movingGateThirdMeasure := by
    convert hMi.const_mul P using 1
    funext p
    ring
  let : SFinite movingGateThirdMeasure := by unfold movingGateThirdMeasure; infer_instance
  obtain ⟨y,hy,hyN⟩ := moving_spectral_fourier_weight_graph A E hE D
    (Nat.cast_nonneg m) hq hτ hb hRq hF hi (fun p => hPhase (τ p))
  refine ⟨y, ?_, hyN.trans ?_⟩
  · change Graph (E.power m) (D.symm (A.bounded g (D v)) - pol) y
    rw [hEq]
    exact hy
  · let W (p : ℝ × ℝ) := ‖b p‖ * (1 + |τ p|)^(2*m)
    have hCost : (∫ p, ‖b p‖ * (P * (1 + |τ p|)^(2*m)) ∂movingGateThirdMeasure) =
        P * (∫ p, W p ∂movingGateThirdMeasure) := by
      rw [← integral_const_mul (μ := movingGateThirdMeasure) P W]
      apply integral_congr_ae
      exact ae_of_all _ (fun p => by dsimp [W]; ring)
    rw [hCost]
    exact mul_le_mul_of_nonneg_left hMass hP

end QG.Scalar.Fields
