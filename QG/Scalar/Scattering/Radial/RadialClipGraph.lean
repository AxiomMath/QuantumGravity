import QG.Scalar.Scattering.Radial.RadialClip
import QG.Spectral.Cuts
import QG.Spectral.Transport

/-! The clipped natural-number weights test the full physical number powers. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel Recognition QG.Spectral
open private jointEvent_empty from QG.Scalar.Scattering.UpperClock.Operators.UpperJointSpectralEvents

variable {c : Constants} {x : Realized c}

theorem radialNumber_nonnegative (x : Realized c) : x.F.number.nonnegative := by
  unfold Spectrum.nonnegative
  rw [← radialNumber_P_preimage x measurableSet_Iio]
  have he : (fun n : ℕ => (n : ℝ)) ⁻¹' Iio 0 = ∅ := by
    ext n
    simp only [mem_preimage, mem_Iio, mem_empty_iff_false, iff_false]
    exact not_lt_of_ge (Nat.cast_nonneg n)
  rw [he, jointEvent_empty]

private theorem radialNumber_power_graph {r : ℕ} {v w : x.H.E} :
    Graph (x.F.number.power (r : ℝ)) v w ↔
      Graph ((radialNumber x).mult (powerSymbol (r : ℝ) ∘ (fun n : ℕ => (n : ℝ)))) v w := by
  let q (n : ℕ) : ℝ := n
  have hq : Measurable q := measurable_of_countable _
  have ht : Transported x.F.number (marginal (radialNumber x) hq).spectral
      (LinearIsometryEquiv.refl ℂ x.H.E) := by
    intro B hB u
    change x.F.number.P B u = (radialNumber x).P (q ⁻¹' B) u
    rw [radialNumber_P_preimage x hB]
  exact (transportGraph ht (powerMeas (r : ℝ)) v w).trans
    (marginalGraph (radialNumber x) hq (powerMeas (r : ℝ)) v w)

private theorem radialClip_symbol_eventually (r k : ℕ) :
    Tendsto (fun L => radialClipSymbol 0 L r k) atTop (𝓝 (powerSymbol (r : ℝ) (k : ℝ))) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop k] with L hL
  simp only [radialClipSymbol, min_eq_right hL, zero_max, powerSymbol, Real.rpow_natCast,
    Nat.cast_add, Nat.cast_one, Complex.ofReal_pow, Complex.ofReal_add, Complex.ofReal_one,
    Complex.ofReal_natCast]

/-- A uniform bound on all clipped norms is a bound on the full number power. -/
theorem radialClip_graphBound {r : ℕ} {v : x.H.E} {C : ℝ}
    (h : ∀ L, ‖radialClip (radialNumber x) 0 L r v‖ ≤ C) :
    x.F.number.graphBound (r : ℝ) v C := by
  let S := radialNumber x
  let f := powerSymbol (r : ℝ) ∘ (fun n : ℕ => (n : ℝ))
  have hlim : ∀ᵐ k ∂S.law v, Tendsto (fun L => radialClipSymbol 0 L r k) atTop (𝓝 (f k)) :=
    ae_of_all _ (radialClip_symbol_eventually r)
  obtain ⟨w, hw, hnorm⟩ := graphOfCutBound (measurable_of_countable f)
    (fun L => (radialClipSymbol_bb 0 L r).1) hlim
    (Frequently.of_forall fun L => ⟨_, graphBounded S (radialClipSymbol_bb 0 L r) v, h L⟩)
  exact ⟨w, radialNumber_power_graph.mpr hw, hnorm⟩

/-- On the full number graph, every clipped norm is bounded by the graph value. -/
theorem radialClip_norm_le_of_graph {r : ℕ} {v w : x.H.E}
    (hw : Graph (x.F.number.power (r : ℝ)) v w) (L : ℕ) :
    ‖radialClip (radialNumber x) 0 L r v‖ ≤ ‖w‖ := by
  let S := radialNumber x
  let f := powerSymbol (r : ℝ) ∘ (fun n : ℕ => (n : ℝ))
  have hdom (k : ℕ) : ‖radialClipSymbol 0 L r k‖ ≤ 1 * ‖f k‖ := by
    rw [radialClipSymbol_norm]
    simp only [f, Function.comp_apply, powerSymbol, Real.rpow_natCast, Complex.norm_real,
      Real.norm_of_nonneg (pow_nonneg (by positivity : 0 ≤ 1 + (k : ℝ)) _),
      one_mul, zero_max, Nat.cast_add, Nat.cast_one]
    exact pow_le_pow_left₀ (by positivity)
      (add_le_add_right (Nat.cast_le.mpr (min_le_right L k)) 1) _
  obtain ⟨z, hz, hnorm⟩ := graphOfDomination (radialClipSymbol_bb 0 L r).1
    (measurable_of_countable f) (radialNumber_power_graph.mp hw) zero_le_one (ae_of_all _ hdom)
  rw [graphUnique hz (graphBounded S (radialClipSymbol_bb 0 L r) v), one_mul] at hnorm
  exact hnorm

/-- The full number graph bound is equivalent to a uniform bound on the
ordinary clipped number weights at the same order and with the same constant. -/
theorem radialClip_graphBound_iff {r : ℕ} {v : x.H.E} {C : ℝ} :
    x.F.number.graphBound (r : ℝ) v C ↔
      ∀ L, ‖radialClip (radialNumber x) 0 L r v‖ ≤ C := by
  constructor
  · rintro ⟨w, hw, hC⟩ L
    exact (radialClip_norm_le_of_graph hw L).trans hC
  · exact radialClip_graphBound

end QG.Scalar.Scattering
