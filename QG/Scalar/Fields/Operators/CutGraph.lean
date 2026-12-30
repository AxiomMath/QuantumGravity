import QG.Scalar.Fields.Operators.Extension
import QG.Spectral.Forms

/-! The cut Stone generator on commuting exponential vectors. -/

noncomputable section
open MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Fields
open ScalarModel Boson Recognition

variable {c : Constants} {H : Hilbert}

/-- Every valid cut amplitude has the exact weak symbol on commuting exponential vectors. -/
theorem cut_graph (a : Shear c) (S : Sectors H) (b : WhiteBasis) {f : Amp}
    (hf : Amplitude f) {A : Spectrum H} (ha : Stone A (fun t => a.W S b (t • f)))
    (v : realFrameSpace) :
    ∃ y, Graph A.operator (S.expVec (configuration v)) y ∧
      ∀ u : realFrameSpace, ⟪S.expVec (configuration u), y⟫_ℂ =
        a.symbol f u v * Complex.exp (pairAmp (configuration u) (configuration v)) := by
  have hshift (t : ℝ) : shift (t • f) = t • shift f := shift_smul t hf
  have hprod : Stone A (fun t => (a.twist S b (t • shift f)).trans
      (S.displacement (t • f))) := by
    simpa only [Shear.W, hshift] using ha
  have hv := config_valid v
  obtain ⟨y, hy, h⟩ := stone_product (fun t => S.displacement (t • f))
    (fun t => a.twist S b (t • shift f)) hprod
    (fun w => by rw [zero_smul, S.displacement_zero])
    (fun w => by rw [zero_smul, Shear.twist_zero]) (S.expVec (configuration v))
    (S.displacement_local hf hv) (a.twist_local S b _ v)
  refine ⟨y, hy, fun u => ?_⟩
  have hc := (ordinary_continuous S hf (S.expVec (configuration u))).continuousAt (x := 0)
  have he := h _ _ _ hc (S.displacement_derivative hf hv (config_valid u))
    (a.twist_derivative S b _ v u)
  rw [mul_assoc Complex.I (3 / (c.hbar : ℂ))] at he
  apply mul_left_cancel₀ Complex.I_ne_zero
  rw [he, Shear.symbol]
  linear_combination (pairAmp (configuration u) f - pairAmp f (configuration v)) *
    Complex.exp (pairAmp (configuration u) (configuration v)) * Complex.I_sq

variable (x : Realized c) (a : Shear c) (S : Sectors x.H) (b : WhiteBasis)
  (hx : x.θ.boundary = a.boundary S b)

include hx in
/-- The graph and its matrix elements transport to every field extending this boundary. -/
theorem fieldAt_graph (w : Field x) {f : Amp} (hf : Amplitude f) (v : realFrameSpace) :
    ∃ y, Graph (w.Φ f).operator (x.J (S.expVec (configuration v))) y ∧
      ∀ u : realFrameSpace, ⟪x.J (S.expVec (configuration u)), y⟫_ℂ =
        a.symbol f u v * Complex.exp (pairAmp (configuration u) (configuration v)) := by
  obtain ⟨y, hy, hsymbol⟩ := cut_graph a S b hf (generators_spec a S b hf).1 v
  refine ⟨x.J y, (field_graph x a S b hx w hf freqMeas _ _).mp hy, fun u => ?_⟩
  rw [x.J.inner_map_map, hsymbol]

include hx in
/-- An identification fixing the vacuum gives a ground state in the cut generator domain
with vanishing first spectral moment. -/
theorem fieldAt_ground (w : Field x) (hJ : x.J S.vac = S.vac) {f : Amp} (hf : Amplitude f) :
    x.o ∈ (w.Φ f).operator.domain ∧ rawMean (w.Φ f) x.o = 0 := by
  have ho : x.o = S.vac := by
    have h := x.Q.vacuum
    change x.o = x.θ.boundary.fock.o at h
    rw [hx] at h
    exact h
  have hcfg : S.expVec (configuration 0) = S.vac :=
    S.expVec_congr (config_valid 0) zero_amplitude config_zero
  obtain ⟨y, hy, hsymbol⟩ := fieldAt_graph x a S b hx w hf 0
  rw [hcfg, hJ, ← ho] at hy
  have hl : pairAmp (configuration 0) f = 0 := by
    rw [realFrame_pair_congr config_zero Filter.EventuallyEq.rfl]
    simp [pairAmp]
  have hr : pairAmp f (configuration 0) = 0 := by
    rw [realFrame_pair_congr Filter.EventuallyEq.rfl config_zero]
    simp [pairAmp]
  have hzero : ⟪x.o, y⟫_ℂ = 0 := by
    have h := hsymbol 0
    rw [hcfg, hJ, ← ho] at h
    simpa [Shear.symbol, hl, hr] using h
  refine ⟨hy.choose, ?_⟩
  change (∫ e, e ∂(w.Φ f).law x.o) = 0
  rw [← Spectral.operatorPair hy, hzero, Complex.zero_re]

end QG.Scalar.Fields
