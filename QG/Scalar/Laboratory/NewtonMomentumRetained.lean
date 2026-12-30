import QG.Scalar.Fields.Newton.Cubic.NewtonRadialTrial

/-! A temporal cutoff for a spatially controlled Newton entry. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Laboratory

open ScalarModel Recognition Fields QG.Spectral

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {pack : Packets x}
    {collision : CollisionData} {F : Factors x}

set_option maxHeartbeats 900000 in
/-- A temporal graph on the comparison vector and a spatial graph on the
pulsed entry give a radial approximation by a vector with a centered
energy graph. -/
theorem newton_momentum_retained (R : Canonical.RadialProduct.Data pack collision F) :
    ∃ K ≥ (0 : ℝ), ∀ {a L : ℝ}, 0 ≤ a → 0 < L → ∀ u v y k : x.H.E,
      let V := R.pulse.apply u
      Graph (R.upper.fit.flat.mult fun p => ((p.1 - a : ℝ) : ℂ)) v y →
      Graph (x.F.charge.mult fun p => (‖p.2‖ : ℂ)) V k →
      ∃ u' y' : x.H.E, ‖F.radial u - u'‖ ≤ 2 * ‖V - v‖ + ‖y‖ / L ∧
        Graph x.F.energy.operator u' y' ∧
        ‖y' - a • u'‖ ≤ K * ‖u‖ + (L * ‖V - v‖ + ‖y‖ + ‖k‖) := by
  obtain ⟨K, hK, hRadial⟩ := newton_radial_entry R
  refine ⟨K, hK, ?_⟩
  intro a L ha hL u v y k V hy hk
  let A := R.upper.fit.flat
  let e (p : Four) : ℂ := (p.1 - a : ℝ)
  let s : Set Four := {p | |p.1 - a| ≤ L}
  let P := A.P s
  have he : Measurable e := (measurable_fst.sub_const _).complex_ofReal
  have hs : MeasurableSet s :=
    measurableSet_le (measurable_fst.sub_const a).abs measurable_const
  have hContract (b : x.H.E) : ‖P b‖ ≤ ‖b‖ :=
    Events.contract ⟨A.P, A.unit, A.symm, A.inter⟩ hs b
  have hTail : ‖v - P v‖ ≤ ‖y‖ / L := by
    have hDom (p : Four) : ‖ind sᶜ p‖ ≤ L⁻¹ * ‖e p‖ := by
      by_cases hp : p ∈ s
      · rw [show ind sᶜ p = 0 by simp [ind, hp], norm_zero]
        exact mul_nonneg (inv_nonneg.mpr hL.le) (norm_nonneg _)
      · rw [show ind sᶜ p = 1 by simp [ind, hp], norm_one,
          show e p = ((p.1 - a : ℝ) : ℂ) from rfl,
          Complex.norm_real, Real.norm_eq_abs, ← div_eq_inv_mul, le_div_iff₀ hL, one_mul]
        exact le_of_lt (lt_of_not_ge hp)
    obtain ⟨b, hb, hbN⟩ := graphOfDomination (indBB hs.compl).1 he hy
      (inv_nonneg.mpr hL.le) (Eventually.of_forall hDom)
    have hKeep : Graph (A.mult (ind s)) v (P v) := by
      rw [show P = A.bounded (ind s) from (boundedInd A hs).symm]
      exact graphBounded A (indBB hs) v
    have hSum := graphAdd (indBB hs).1 (indBB hs.compl).1 hKeep hb
    have hInd : ind s + ind sᶜ = (1 : Four → ℂ) := by
      funext p
      by_cases hp : p ∈ s <;> simp [ind, hp]
    rw [hInd] at hSum
    have hDiff : v - P v = b :=
      sub_eq_iff_eq_add.mpr ((graphUnique hSum (graphOne A v)).symm.trans (add_comm _ _))
    rw [hDiff, div_eq_inv_mul]
    exact hbN
  let t := P (V - v)
  have hSupport : ∀ᵐ p ∂A.law t, p ∈ s := by
    change ∀ᵐ p ∂A.law (A.P s (V - v)), p ∈ s
    rw [projLaw A hs]
    exact ae_restrict_mem hs
  obtain ⟨b, hb, hbN⟩ := graphOfDomination he bbOne.1 (graphOne A t) hL.le
    (hSupport.mono fun p hp => by
      change |p.1 - a| ≤ L at hp
      simpa only [e, Complex.norm_real, Real.norm_eq_abs, Pi.one_apply, norm_one, mul_one]
        using hp)
  have hTime : Graph (A.mult e) (P V) (b + P y) := by
    have hProjected := projectionGraph hs he hy
    have hBoth : Graph (A.mult e) (t + P v) (b + P y) :=
      graphMem.mpr ((A.mult e).graph.add_mem (graphMem.mp hb) (graphMem.mp hProjected))
    dsimp only [t] at hBoth
    rwa [← map_add, sub_add_cancel] at hBoth
  have heN : ‖b + P y‖ ≤ L * ‖V - v‖ + ‖y‖ :=
    (norm_add_le _ _).trans
      (add_le_add (hbN.trans (mul_le_mul_of_nonneg_left (hContract (V - v)) hL.le)) (hContract y))
  let f (p : Space3) : ℂ := (‖p‖ : ℝ)
  have hf : Measurable f := measurable_norm.complex_ofReal
  have hkFlat : Graph (A.mult fun p => f p.2) V k :=
    (newton_fitted_spatial_graph R.upper.fit hf V k).mpr hk
  have hSpatial : Graph (x.F.charge.mult fun p => f p.2) (P V) (P k) :=
    (newton_fitted_spatial_graph R.upper.fit hf (P V) (P k)).mp
      (projectionGraph hs (hf.comp measurable_snd) hkFlat)
  let u₀ := R.pulse.apply.symm (P V)
  have hPulse : R.pulse.apply u₀ = P V := R.pulse.apply.apply_symm_apply _
  obtain ⟨y', hy', hy'N⟩ := hRadial a 0 u₀ (b + P y) (P k)
    (by simpa only [hPulse] using hTime) (by simpa only [hPulse, sub_zero] using hSpatial)
  refine ⟨F.radial u₀, y', ?_, hy', ?_⟩
  · rw [← map_sub, F.radial.norm_map, ← R.pulse.apply.norm_map (u - u₀), map_sub, hPulse]
    have hProjError : ‖P v - P V‖ ≤ ‖V - v‖ := by
      rw [← map_sub, norm_sub_rev V v]
      exact hContract (v - V)
    calc
      ‖V - P V‖ ≤ ‖V - v‖ + ‖v - P V‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ ‖V - v‖ + (‖v - P v‖ + ‖P v - P V‖) :=
        add_le_add le_rfl (norm_sub_le_norm_sub_add_norm_sub _ _ _)
      _ ≤ ‖V - v‖ + (‖y‖ / L + ‖V - v‖) :=
        add_le_add le_rfl (add_le_add hTail hProjError)
      _ = _ := by ring
  · rw [norm_zero, max_eq_left ha] at hy'N
    have hu₀ : ‖u₀‖ ≤ ‖u‖ := by
      rw [← R.pulse.apply.norm_map u₀, hPulse, ← R.pulse.apply.norm_map u]
      exact hContract V
    calc
      _ ≤ K * ‖u₀‖ + (‖b + P y‖ + ‖P k‖) := hy'N
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hu₀ hK) (add_le_add heN (hContract k))

end QG.Scalar.Laboratory
