import QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingColourFit
import QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingOuterGuard
import QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingFitProjection
import QG.Scalar.Scattering.UpperClock.Operators.UpperFitCompletion

/-! The fitted-source norm on the outgoing middle packet after the
outer map. The tail beyond the ultrasoft cap is paid in the original
ordinary shifted energy graph. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson Recognition Canonical Scattering QG.Spectral
open private energy_bounded_wave from QG.Boson.JointFlight
open private projection_norm_le_one from QG.Scalar.Scattering.UpperClock.Operators.UpperFitCompletion
open private reached_wait_tail_power
  from QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonReachedWaitRegistration
open private response_projection_complement from QG.Scalar.Fields.Probes.Moments.ResponseWaitTransport
open private reached_projection_contract from QG.Scalar.Fields.Returns.Gap.RareReturnReachedRadialCarry
open private upper_tail_cut_weight from QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingRegisteredTail

variable {c : Constants} {x : Realized c} {factors : Factors x}

set_option maxHeartbeats 1200000 in
/-- At a growing upper cap the fitted source of the inner image vanishes.
The outer map leaves the ultrasoft part fixed, so projecting the reached
vector costs only the ordinary graph tail and the prefix replacement
error in Hilbert norm. The count threshold is arbitrary. -/
theorem rareReturn_outgoing_fit_after_outer {N : ℕ} (C : WickVertexCubeFamily N)
    (ramp : WickShellRamp) {ρ : ℝ → ℝ} (windows : SplittingWindows N c)
    (hd : 25 ≤ windows.d) {pack : Packets x} {collision : CollisionData}
    (radial : RadialProduct.Data pack collision factors) (S : Sectors x.H)
    (hF : x.F = S.fock c.hbar) (Z O : Unitary x.H x.H)
    (hZ : windows.Rotation C ramp ρ S Z)
    (hOuter : ∀ {a : ℝ}, 1 ≤ a → ∀ z : x.H.E,
      (∀ n, ∀ᵐ p ∂volume, S.wave n z p ≠ 0 →
        (freeTotal c.hbar p).1 ≤ c.mass*a ∧ ∀ i, frequency c (p i) < (a^4)⁻¹) →
      O z = z)
    {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ ≤ 1/32) (j : ℕ) :
    ∀ᶠ L : ℝ in atTop, ∀ {v vReached z : x.H.E},
      (∀ n, ∀ᵐ p ∂volume, (∃ i : Fin n, 1/L^(1/4 : ℝ) < ‖p i‖) → S.wave n v p = 0) →
      Graph (x.F.energy.power (32*j)) (Z v) z →
      ∀ Q : ℝ, let mid := x.F.energy.P (Icc (c.mass*radial.M.B) (c.mass*L^δ))
      let high := x.F.number.P (Ioi Q)
      ‖radial.upper.fit.X (high (mid vReached))‖ ≤
        ‖vReached-O (Z v)‖ + 2*c.mass^(-(32*j : ℝ))*L^(-(j : ℝ))*‖z‖ := by
  let E := x.F.energy
  let b (L : ℝ) := c.length*L^(-(1/16) : ℝ)
  have hLim : Tendsto b atTop (𝓝 0) := by
    simpa only [b, mul_zero] using
      (tendsto_rpow_neg_atTop (show 0 < (1/16 : ℝ) by norm_num)).const_mul c.length
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    rareReturn_outgoing_inner_fit_zero C ramp windows hd radial S hF Z hZ hδ hδ',
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/4)).eventually
      (rareReturn_outgoing_colour_support C ramp windows hd S Z hZ
        (κ := 1/4) (by norm_num) (by norm_num)),
    hLim.eventually_lt_const (by norm_num : (0 : ℝ) < 1)] with L hL hFit hSoft hSmall
  intro v vReached z hv hz Q mid high
  let a := L^(1/32 : ℝ)
  let J := E.P (Iic (c.mass*a))
  let T := E.P (Ioi (c.mass*a))
  have hL₀ := zero_lt_one.trans_le hL
  have ha : 1 ≤ a := Real.one_le_rpow hL (by norm_num)
  have ha₀ : 0 ≤ c.mass*a := by positivity [planck_pos c, zero_le_one.trans ha]
  have hSupport (n : ℕ) : ∀ᵐ p ∂volume, S.wave n (Z v) p ≠ 0 →
      ∀ i : Fin n, frequency c (p i) < (a^4)⁻¹ := by
    filter_upwards [hSoft v hv n] with p hp hne i
    have hLeg : ‖p i‖ ≤ L^(-(3/16) : ℝ) := by
      by_contra! h
      apply hne (hp ⟨i, ?_⟩)
      rwa [← Real.rpow_mul hL₀.le,
        show (1/4 : ℝ)*(-1+(1/4 : ℝ)) = -(3/16 : ℝ) by norm_num]
    have hWidth : (a^4)⁻¹ = L^(-(1/8) : ℝ) := by
      dsimp only [a]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hL₀.le, ← Real.rpow_neg hL₀.le]
      norm_num
    rw [frequency, hWidth]
    calc
      _ ≤ c.length*L^(-(3/16) : ℝ) := mul_le_mul_of_nonneg_left hLeg (Real.sqrt_nonneg _)
      _ = b L * L^(-(1/8) : ℝ) := by dsimp only [b]; rw [mul_assoc, ← Real.rpow_add hL₀]; norm_num
      _ < _ := by
        have h := mul_lt_mul_of_pos_right hSmall (Real.rpow_pos_of_pos hL₀ (-(1/8) : ℝ))
        simpa only [one_mul] using h
  have hEntered (n : ℕ) : ∀ᵐ p ∂volume, S.wave n (J (Z v)) p ≠ 0 →
      (freeTotal c.hbar p).1 ≤ c.mass*a ∧ ∀ i, frequency c (p i) < (a^4)⁻¹ := by
    have hWave := energy_bounded_wave S (h := c.hbar)
      (indBB (measurableSet_Iic (a := c.mass*a))) n (Z v)
    rw [boundedInd _ measurableSet_Iic, ← hF] at hWave
    filter_upwards [hWave, hSupport n] with p hp hLeg hne
    have hb : (freeTotal c.hbar p).1 ∈ Iic (c.mass*a) := by
      by_contra hOut
      exact hne (by rw [hp, ind, indicator_of_notMem hOut, zero_smul])
    have hn : S.wave n (Z v) p ≠ 0 := by
      intro hzero
      exact hne (by rw [hp, hzero, smul_zero])
    exact ⟨hb, hLeg hn⟩
  have hO := hOuter ha (J (Z v)) hEntered
  have hSplit : J (Z v) + T (Z v) = Z v := by
    simpa only [J,T,compl_Iic] using
      response_projection_complement (x := x) (Iic (c.mass*a)) measurableSet_Iic (Z v)
  have hDiff : O (Z v) - Z v = O (T (Z v)) - T (Z v) := by
    conv_lhs => rw [← hSplit, O.map_add, hO]
    abel
  have hE := (freeOrbit x.F c.quantum).positive
  obtain ⟨zT,hzT,hNorm⟩ := reached_wait_tail_power E hE (q := 0) ha₀
    (show 0 ≤ (32*j : ℝ) by positivity) (by simpa only [zero_add] using hz)
  rw [powerZero] at hzT
  have hTail : ‖T (Z v)‖ ≤ (1+c.mass*a)^(-(32*j : ℝ))*‖z‖ := by
    exact hzT.symm ▸ hNorm
  have hSmallTail : ‖O (Z v) - Z v‖ ≤
      2*c.mass^(-(32*j : ℝ))*L^(-(j : ℝ))*‖z‖ := by
    rw [hDiff]
    calc
      _ ≤ 2*‖T (Z v)‖ := by
        simpa only [O.norm_map, two_mul] using norm_sub_le (O (T (Z v))) (T (Z v))
      _ ≤ 2*((1+c.mass*a)^(-(32*j : ℝ))*‖z‖) := by gcongr
      _ ≤ 2*(c.mass^(-(32*j : ℝ))*L^(-(j : ℝ))*‖z‖) := by
        gcongr
        exact upper_tail_cut_weight c j hL
      _ = _ := by ring
  let F := radial.upper.fit
  have hZero : F.X (high (mid (Z v))) = 0 := by
    have hMove := DFunLike.congr_fun (rareReturn_outgoing_fit_commutes_count F
      (measurableSet_Ioi (a := Q))).eq (mid (Z v))
    change F.X (high (mid (Z v))) = high (F.X (mid (Z v))) at hMove
    rw [hMove, hFit v hv, map_zero]
  let P : Op x.H := F.X * high * mid
  have hContract (u : x.H.E) : ‖P u‖ ≤ ‖u‖ := calc
    _ ≤ ‖high (mid u)‖ := by
      simpa only [P, mul_apply_eq_comp, one_mul] using
        F.X.le_of_opNorm_le (projection_norm_le_one F.projection) (high (mid u))
    _ ≤ ‖mid u‖ := reached_projection_contract x.F.number measurableSet_Ioi _
    _ ≤ ‖u‖ := reached_projection_contract E measurableSet_Icc _
  have hPv : P (Z v) = 0 := hZero
  change ‖P vReached‖ ≤ _
  calc
    _ = ‖P (vReached - Z v)‖ := by rw [map_sub, hPv, sub_zero]
    _ ≤ ‖vReached - Z v‖ := hContract _
    _ ≤ ‖vReached - O (Z v)‖ + ‖O (Z v) - Z v‖ := by
      simpa only [sub_add_sub_cancel] using
        norm_add_le (vReached - O (Z v)) (O (Z v) - Z v)
    _ ≤ _ := add_le_add le_rfl hSmallTail

end QG.Scalar.Fields
