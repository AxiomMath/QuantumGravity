import QG.Canonical.BlackHoles.Capture

/-! The actual least native taper bandwidth on the two occupied slabs,
before changing from native frequencies to the dilated field. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Binding

open QG.ScalarModel QG.ScalarModel.BH
open QG.Canonical.BH (chosenBandwidth carrier)
open QG.Canonical.BH.AxialInput

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x} {J : ℝ}
  {F : Barrier} {B : QG.Canonical.BH.System w f J F} {first R : ℝ}

private theorem native_band_slow (s : Schedule) :
    Tendsto s.band atTop atTop ∧ subpower atTop r s.band 0 ∧ ∀ j, 0 < s.band j :=
  s.slow s.band (by simp)

/-- The bandwidth is attained on one of the actual regular dyads. -/
theorem chosenBandwidth_attained (D : NativeBands B.Y.path first) (hR : first ≤ R) :
    ∃ j ∈ regularIndices B.pair R, B.clock.s.band j = chosenBandwidth B R :=
  (D.minimum R hR).1

theorem chosenBandwidth_pos (D : NativeBands B.Y.path first) (hR : first ≤ R) :
    0 < chosenBandwidth B R := by
  obtain ⟨j, _, hj⟩ := chosenBandwidth_attained D hR
  rw [← hj]
  exact (native_band_slow B.clock.s).2.2 j

private theorem regular_radius_bounds {R : ℝ} (hR : 0 < R) {j : ℕ}
    (hj : j ∈ regularIndices B.pair R) :
    (sInf (slabEnergies B.pair) / 3) * R ≤ r j ∧ r j ≤ (3 * sSup (slabEnergies B.pair)) * R := by
  exact ⟨(le_div_iff₀ hR).mp hj.1, (div_le_iff₀ hR).mp hj.2⟩

/-- The same minimum has the logarithmic lower and subpower upper bounds
required by the canonical occupation. No monotonicity of `band` is assumed. -/
theorem chosenBandwidth_growth (D : NativeBands B.Y.path first) :
    big atTop (fun R => 1 + Real.log R) (chosenBandwidth B) ∧
      subpower atTop id (chosenBandwidth B) 0 := by
  let a := sInf (slabEnergies B.pair) / 3
  let b := 3 * sSup (slabEnergies B.pair)
  have ha : 0 < a := div_pos D.extrema.2.2 (by norm_num)
  have hslow := native_band_slow B.clock.s
  constructor
  · refine ⟨2, by norm_num, ?_⟩
    filter_upwards [eventually_ge_atTop first, eventually_gt_atTop (0 : ℝ),
      Real.tendsto_log_atTop.eventually_ge_atTop (max 0 (-2 * Real.log a))] with R hfirst hR hlog
    obtain ⟨j, hreg, hj⟩ := chosenBandwidth_attained D hfirst
    have hr := (regular_radius_bounds (B := B) hR hreg).1
    have hlogj := (Real.log_le_log (mul_pos ha hR) hr)
    rw [Real.log_mul ha.ne' hR.ne'] at hlogj
    have hb := B.clock.s.aperture j
    rw [← hj, abs_of_pos (hslow.2.2 j), abs_of_nonneg (by linarith [le_max_left 0 (-2 * Real.log a)] :
      0 ≤ 1 + Real.log R)]
    linarith [le_max_right 0 (-2 * Real.log a)]
  · intro ε hε
    obtain ⟨j₀, h₀⟩ := eventually_atTop.mp (hslow.2.1 (ε / 2) (by positivity))
    filter_upwards [eventually_ge_atTop first, eventually_gt_atTop (0 : ℝ),
      eventually_gt_atTop (r j₀ / a), eventually_ge_atTop b] with R hfirst hR hr hb
    obtain ⟨j, hreg, hj⟩ := chosenBandwidth_attained D hfirst
    have hBounds := regular_radius_bounds (B := B) hR hreg
    have hj₀ : j₀ ≤ j := by
      by_contra! h
      have hjle : r j ≤ r j₀ := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) h.le
      exact (hjle.trans_lt ((div_lt_iff₀ ha).mp hr |>.trans_eq (mul_comm R a))).not_ge hBounds.1
    change |chosenBandwidth B R| ≤ R ^ (0 + ε)
    rw [← hj, zero_add]
    calc
      |B.clock.s.band j| ≤ r j ^ (ε / 2) := by simpa only [zero_add] using h₀ j hj₀
      _ ≤ (R * R) ^ (ε / 2) := by
        apply Real.rpow_le_rpow (show 0 ≤ r j by unfold r; positivity) _ (by positivity)
        exact hBounds.2.trans (mul_le_mul_of_nonneg_right hb hR.le)
      _ = R ^ ε := by rw [Real.mul_rpow hR.le hR.le, ← Real.rpow_add hR]; ring_nf

/-- The actual carrier grows and is inside the plateau at every relevant
native cut, before the dilation to physical frequency. -/
theorem chosenCarrier_tendsto (D : NativeBands B.Y.path first) :
    Tendsto (carrier B) atTop atTop := by
  have h := (chosenBandwidth_growth D).1
  obtain ⟨C, hC, hbound⟩ := h
  have hb : Tendsto (chosenBandwidth B) atTop atTop := by
    apply tendsto_atTop.2
    intro z
    filter_upwards [eventually_ge_atTop first, hbound,
      Real.tendsto_log_atTop.eventually_ge_atTop (max 0 (C * z))] with R hR hA hl
    have hp := chosenBandwidth_pos D hR
    rw [abs_of_pos hp, abs_of_nonneg (by linarith [le_max_left 0 (C * z)] : 0 ≤ 1 + Real.log R)] at hA
    apply le_of_mul_le_mul_left (a := C) _ hC
    linarith [le_max_right 0 (C * z)]
  exact Real.tendsto_sqrt_atTop.comp hb

theorem carrier_native_plateau (D : NativeBands B.Y.path first) :
    ∀ᶠ R in atTop, ∀ j ∈ regularIndices B.pair R, ∀ ξ : ℝ, ξ ≤ carrier B R →
      D.taper (ξ / B.clock.s.band j) = 1 := by
  filter_upwards [eventually_ge_atTop first, (chosenCarrier_tendsto D).eventually_ge_atTop (2 : ℝ)] with R hR hκ
  intro j hj ξ hξ
  have hb : chosenBandwidth B R ≤ B.clock.s.band j := (D.minimum R hR).2 ⟨j, hj, rfl⟩
  have hpos := (native_band_slow B.clock.s).2.2 j
  have hκsq : carrier B R ^ 2 = chosenBandwidth B R := Real.sq_sqrt (chosenBandwidth_pos D hR).le
  apply D.edges.1 _
  apply (div_le_iff₀ hpos).mpr
  nlinarith only [hξ, hκ, hκsq, hb, mul_nonneg (show 0 ≤ carrier B R by linarith) (show 0 ≤ carrier B R - 2 by linarith)]

end QG.Scalar.Binding
