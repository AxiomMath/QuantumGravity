import QG.Scalar.Fields.Newton.Cubic.NewtonRadialTrial
import QG.Scalar.Fields.Newton.Cubic.NewtonSpatialOpening

/-! The retained radial graph and the centred spatial graph of the pulsed launch. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {pack : Packets x}
    {collision : CollisionData} {F : Factors x}

set_option maxHeartbeats 900000 in
/-- A temporal graph on the comparison vector and a spatial graph on the
pulsed entry give a radial approximation with energy graph centred
at the maximum of the temporal and spatial centres. -/
theorem newton_retained_pulse (R : Canonical.RadialProduct.Data pack collision F) :
    ∃ K ≥ (0 : ℝ), ∀ {a L : ℝ} {P : Space3}, 0 < L → ∀ u v y k : x.H.E,
      let V := R.pulse.apply u
      Graph (R.upper.fit.flat.mult fun p => ((p.1 - a : ℝ) : ℂ)) v y →
      Graph (x.F.charge.mult fun p => (‖p.2 - P‖ : ℂ)) V k →
      ∃ u' y' : x.H.E, ‖F.radial u - u'‖ ≤ 2 * ‖V - v‖ + ‖y‖ / L ∧
        Graph x.F.energy.operator u' y' ∧
        ‖y' - max a ‖P‖ • u'‖ ≤ K * ‖u‖ + (L * ‖V - v‖ + ‖y‖ + ‖k‖) := by
  obtain ⟨K, hK, hRadial⟩ := newton_radial_entry R
  refine ⟨K, hK, ?_⟩
  intro a L P hL u v y k V hy hk
  let A := R.upper.fit.flat
  let e (p : Four) : ℂ := (p.1 - a : ℝ)
  let s : Set Four := {p | |p.1 - a| ≤ L}
  let Q := A.P s
  have he : Measurable e := (measurable_fst.sub_const _).complex_ofReal
  have hs : MeasurableSet s :=
    measurableSet_le (measurable_fst.sub_const a).abs measurable_const
  have hContract (b : x.H.E) : ‖Q b‖ ≤ ‖b‖ :=
    Events.contract ⟨A.P, A.unit, A.symm, A.inter⟩ hs b
  have hTail : ‖v - Q v‖ ≤ ‖y‖ / L := by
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
    have hKeep : Graph (A.mult (ind s)) v (Q v) := by
      rw [show Q = A.bounded (ind s) from (boundedInd A hs).symm]
      exact graphBounded A (indBB hs) v
    have hSum := graphAdd (indBB hs).1 (indBB hs.compl).1 hKeep hb
    have hInd : ind s + ind sᶜ = (1 : Four → ℂ) := by
      funext p
      by_cases hp : p ∈ s <;> simp [ind, hp]
    rw [hInd] at hSum
    have hDiff : v - Q v = b :=
      sub_eq_iff_eq_add.mpr ((graphUnique hSum (graphOne A v)).symm.trans (add_comm _ _))
    rw [hDiff, div_eq_inv_mul]
    exact hbN
  let t := Q (V - v)
  have hSupport : ∀ᵐ p ∂A.law t, p ∈ s := by
    change ∀ᵐ p ∂A.law (A.P s (V - v)), p ∈ s
    rw [projLaw A hs]
    exact ae_restrict_mem hs
  obtain ⟨b, hb, hbN⟩ := graphOfDomination he bbOne.1 (graphOne A t) hL.le
    (hSupport.mono fun p hp => by
      change |p.1 - a| ≤ L at hp
      simpa only [e, Complex.norm_real, Real.norm_eq_abs, Pi.one_apply, norm_one, mul_one]
        using hp)
  have hTime : Graph (A.mult e) (Q V) (b + Q y) := by
    have hProjected := projectionGraph hs he hy
    have hBoth : Graph (A.mult e) (t + Q v) (b + Q y) :=
      graphMem.mpr ((A.mult e).graph.add_mem (graphMem.mp hb) (graphMem.mp hProjected))
    dsimp only [t] at hBoth
    rwa [← map_add, sub_add_cancel] at hBoth
  have heN : ‖b + Q y‖ ≤ L * ‖V - v‖ + ‖y‖ :=
    (norm_add_le _ _).trans
      (add_le_add (hbN.trans (mul_le_mul_of_nonneg_left (hContract (V - v)) hL.le)) (hContract y))
  let f (p : Space3) : ℂ := (‖p - P‖ : ℝ)
  have hf : Measurable f := by unfold f; fun_prop
  have hkFlat : Graph (A.mult fun p => f p.2) V k :=
    (newton_fitted_spatial_graph R.upper.fit hf V k).mpr hk
  have hSpatial : Graph (x.F.charge.mult fun p => f p.2) (Q V) (Q k) :=
    (newton_fitted_spatial_graph R.upper.fit hf (Q V) (Q k)).mp
      (projectionGraph hs (hf.comp measurable_snd) hkFlat)
  let u₀ := R.pulse.apply.symm (Q V)
  have hPulse : R.pulse.apply u₀ = Q V := R.pulse.apply.apply_symm_apply _
  obtain ⟨y', hy', hy'N⟩ := hRadial a P u₀ (b + Q y) (Q k)
    (by simpa only [hPulse] using hTime) (by simpa only [hPulse] using hSpatial)
  refine ⟨F.radial u₀, y', ?_, hy', ?_⟩
  · rw [← map_sub, F.radial.norm_map, ← R.pulse.apply.norm_map (u - u₀), map_sub, hPulse]
    have hProjError : ‖Q v - Q V‖ ≤ ‖V - v‖ := by
      rw [← map_sub, norm_sub_rev V v]
      exact hContract (v - V)
    calc
      ‖V - Q V‖ ≤ ‖V - v‖ + ‖v - Q V‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ ‖V - v‖ + (‖v - Q v‖ + ‖Q v - Q V‖) :=
        add_le_add le_rfl (norm_sub_le_norm_sub_add_norm_sub _ _ _)
      _ ≤ ‖V - v‖ + (‖y‖ / L + ‖V - v‖) :=
        add_le_add le_rfl (add_le_add hTail hProjError)
      _ = _ := by ring
  · have hu₀ : ‖u₀‖ ≤ ‖u‖ := by
      rw [← R.pulse.apply.norm_map u₀, hPulse, ← R.pulse.apply.norm_map u]
      exact hContract V
    calc
      _ ≤ K * ‖u₀‖ + (‖b + Q y‖ + ‖Q k‖) := hy'N
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hu₀ hK) (add_le_add heN (hContract k))

set_option maxHeartbeats 900000 in
/-- The pulsed vacuum launch has a first spatial graph centred at the
original chart momentum, with a uniform subpower bound on compact labels. -/
theorem newton_launch_spatial (R : Canonical.RadialProduct.Data pack collision F)
    (A : Shear c) (S : Sectors x.H) (B : WhiteBasis) (hFree : x.F = S.fock c.hbar)
    (D : Set Label) (hD : IsCompact D) :
    ∀ᶠ L : ℝ in atTop, ∀ z ∈ D, ∃ k,
      Graph (x.F.charge.mult fun p => (‖p.2 - L • momentum3 z‖ : ℂ))
        (R.pulse.apply (newtonParticleEntry F A S B L z S.vac)) k ∧
      ‖k‖ ≤ L^(1/16 : ℝ) := by
  obtain ⟨C, _, hSpatial⟩ := newton_spatial_opening R A S hFree D hD 1
  have hTop := tendsto_rpow_atTop (by norm_num : 0 < (1/32 : ℝ))
  filter_upwards [eventually_ge_atTop (1 : ℝ), hTop.eventually_ge_atTop C,
    newton_initial_residual_graph A S B D hD 1 (1/32) (by norm_num)]
    with L hLarge hCL hResidual z hz
  have hL : 0 < L := zero_lt_one.trans_le hLarge
  let U := newtonRegularFrame F A S hL (amplitude c.hbar z)
  let Q := (responseLargeKickQuadratic A hL (amplitude c.hbar z)).action S B (-1/c.hbar)
  obtain ⟨w, hw, hwN⟩ := hResidual hL z hz S.vac S.vac
    (relativeEntry_vacuum_joint_graph S c.hbar _)
  rw [S.vac_norm, mul_one] at hwN
  obtain ⟨s, hs, hsN⟩ := (QG.Scalar.Integration.JointOrders.marginals c.quantum (Nat.cast_nonneg 1) hw).2
  obtain ⟨k, hk, hkN⟩ := hSpatial hLarge hL z hz (Q S.vac) s hs
  simp only [pow_one] at hk
  obtain ⟨ζ, hζ, hFrame⟩ := newton_particle_entry_frame F A S B z hL
  have hPulse : R.pulse.apply (newtonParticleEntry F A S B L z S.vac) =
      ζ • R.pulse.apply (U (Q S.vac)) := by
    rw [hFrame, map_smul]
    rfl
  refine ⟨ζ • k, ?_, ?_⟩
  · rw [hPulse]
    exact graphMem.mpr
      ((x.F.charge.mult fun p => (‖p.2 - L • momentum3 z‖ : ℂ)).graph.smul_mem ζ (graphMem.mp hk))
  · rw [norm_smul, hζ, one_mul]
    calc
      ‖k‖ ≤ C * ‖s‖ := hkN
      _ ≤ L^(1/32 : ℝ) * L^(1/32 : ℝ) :=
        mul_le_mul hCL (hsN.trans hwN) (norm_nonneg _) (by positivity)
      _ = L^(1/16 : ℝ) := by rw [← Real.rpow_add hL]; norm_num

end QG.Scalar.Fields
