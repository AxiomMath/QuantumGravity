import QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingColourFit
import QG.Scalar.Dynamics.Radiation.Counting.RareReturnOutgoingLowPrefix

/-! Soft support at both ends of the installed two-colour flight. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Recognition Witness Scattering QG.Spectral Fields
open private outgoing_leg_cap from QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingDressedSupport
open private closing_lower_choose_blocks from QG.Scalar.Fields.Returns.Closing.RareReturnClosingClockLowerSupport
open private outgoing_bounded_energy_support from QG.Scalar.Dynamics.Radiation.Counting.RareReturnOutgoingLowPrefix
open private mass_mul_frequency from QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingRegisteredPrefix
open private reached_prefix_mass_pos from QG.Scalar.Fields.Returns.Gap.RareReturnReachedPrefixSupport

variable {c : Constants} {H : Hilbert} {x : Realized c}

private theorem soft_colour_block {κ : ℝ} (hκ : 0 < κ) (hκ₁ : κ < 1) :
    ∀ᶠ a : ℝ in atTop, ∀ i : Fin 2, ∃ K : ℕ, K % 2 = i.val ∧
      1/a ≤ 6/(2:ℝ)^(K*K) ∧ 6/(2:ℝ)^(K*K) ≤ a^(-1+κ) := by
  let ε := κ/4
  have hε : 0 < ε := by unfold ε; positivity
  have hε₁ : ε < 1 := by unfold ε; linarith
  filter_upwards [eventually_ge_atTop (1 : ℝ), closing_lower_choose_blocks hε hε₁,
    (tendsto_rpow_atTop hε).eventually_ge_atTop 6] with a ha hChoose hSix
  obtain ⟨K₀,K₁,hK₀,hK₁,hNest,hLower,hUpper⟩ := hChoose
  intro i
  obtain ⟨K,hK,hLeft,hRight⟩ : ∃ K : ℕ, K % 2 = i.val ∧ K₁ ≤ K ∧ K ≤ K₀ := by
    fin_cases i
    · exact ⟨K₀,hK₀,hNest,le_rfl⟩
    · exact ⟨K₁,hK₁,le_rfl,hNest⟩
  have ha₀ : 0 < a := zero_lt_one.trans_le ha
  have hPower : a^(1-ε) ≤ a := by
    simpa only [Real.rpow_one] using
      (Real.rpow_le_rpow_of_exponent_le ha (show 1-ε ≤ 1 by linarith))
  refine ⟨K,hK,?_,?_⟩
  · calc
      _ ≤ 6/a := div_le_div_of_nonneg_right (by norm_num) ha₀.le
      _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) (by positivity)
        ((pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul hRight hRight)).trans
          (hUpper.trans hPower))
  · calc
      _ ≤ a^ε / (2 : ℝ)^(K*K) := div_le_div_of_nonneg_right hSix (by positivity)
      _ ≤ a^ε / a^(1-3*ε) := div_le_div_of_nonneg_left (Real.rpow_nonneg ha₀.le _)
        (Real.rpow_pos_of_pos ha₀ _) (hLower.trans
          (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul hLeft hLeft)))
      _ = _ := by rw [← Real.rpow_sub ha₀]; congr 1; unfold ε; ring

set_option maxHeartbeats 1300000 in
/-- In the inverse order choose the two gap blocks at successive scales.
Each no-hard-leg projection commutes with its colour and its inverse. -/
theorem inverse_colour_support {N : ℕ} (C : WickVertexCubeFamily N)
    (ramp : WickShellRamp) {ρ : ℝ → ℝ} (windows : SplittingWindows N c)
    (hd : 25 ≤ windows.d) (S : Sectors H) (Z : Unitary H H)
    (hZ : windows.Rotation C ramp ρ S Z) {κ : ℝ} (hκ : 0 < κ) (hκ₁ : κ < 1) :
    ∀ᶠ a : ℝ in atTop, ∀ u : H.E,
      (∀ n, ∀ᵐ k ∂volume, (∃ j : Fin n, 1/a < ‖k j‖) → S.wave n u k = 0) →
      ∀ n, ∀ᵐ k ∂volume, (∃ j : Fin n, a^(-1+κ) < ‖k j‖) → S.wave n (Z.symm u) k = 0 := by
  obtain ⟨U,W,V,hU,hW,hV,rfl⟩ := hZ
  let ε := κ/2
  have hε : 0 < ε := half_pos hκ
  have hε₁ : ε < 1 := by unfold ε; linarith
  have hOne : ∀ᶠ a : ℝ in atTop, ∀ i : Fin 2, ∀ u : H.E,
      (∀ n, ∀ᵐ k ∂volume, (∃ j : Fin n, 1/a < ‖k j‖) → S.wave n u k = 0) →
      ∀ n, ∀ᵐ k ∂volume, (∃ j : Fin n, a^(-1+ε) < ‖k j‖) →
        S.wave n ((V i 1).symm u) k = 0 := by
    filter_upwards [soft_colour_block hε hε₁] with a ha
    intro i u hu
    obtain ⟨K,hK,hIn,hOut⟩ := ha i
    let r := 6/(2:ℝ)^(K*K)
    let band := {k : Space3 | ‖k‖ ∈ Ioi r}
    have hMeas : MeasurableSet band := measurableSet_Ioi.preimage continuous_norm.measurable
    let P := ((relativeEntry_countBandNumber band hMeas).spectral S).P (Iio 1)
    have hFix : P u = u := (outgoing_leg_cap S r u).mpr fun n =>
      (hu n).mono fun _ hk ⟨j,hj⟩ => hk ⟨j,hIn.trans_lt hj⟩
    have hGap := rareReturn_closing_colour_radial_gap windows hd i K hK
    have hPres : ∀ w, P (V i 1 w) = V i 1 (P w) :=
      (rareReturn_closing_colour_soft_window C ramp ρ windows S i K measurableSet_Ioi
        (U i) (W i) (V i) hGap.1 hGap.2 (hU i) (hW i) (hV i)).1 1
    have hBack : P ((V i 1).symm u) = (V i 1).symm u := by
      apply (V i 1).injective
      rw [← hPres, (V i 1).apply_symm_apply, hFix]
    intro n
    exact (((outgoing_leg_cap S r _).mp hBack) n).mono fun _ hk ⟨j,hj⟩ =>
      hk ⟨j,hOut.trans_lt hj⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), hOne,
    (tendsto_rpow_atTop (sub_pos.mpr hε₁)).eventually hOne] with a ha hOne₁ hOne₀
  intro u hu n
  have ha₀ := zero_lt_one.trans_le ha
  have hCap : 1/a^(1-ε) = a^(-1+ε) := by
    rw [one_div, ← Real.rpow_neg ha₀.le]; congr 1; ring
  have h₁ := hOne₁ 1 u hu
  rw [← hCap] at h₁
  have h₀ := hOne₀ 0 _ h₁ n
  have hOut : (a^(1-ε))^(-1+ε) ≤ a^(-1+κ) := by
    rw [← Real.rpow_mul ha₀.le]
    apply Real.rpow_le_rpow_of_exponent_le ha
    unfold ε
    nlinarith [sq_nonneg κ]
  exact h₀.mono fun _ hk ⟨j,hj⟩ => hk ⟨j,hOut.trans_lt hj⟩


/-- Ordinary one-leg energy and total energy control the square cap.
The same bounds give the strict frequencies needed on the outer map. -/
theorem soft_square_outer (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    {r a h : ℝ} (hh : 0 ≤ h) (hr : h*a < c.mass*r^2) (ha : h < c.mass*(a^4)⁻¹)
    {v : x.H.E} (hLeg : RareReturnLegCap x h v) (hv : boundedEnergy x (c.mass*a) v) :
    QG.Scalar.Integration.SquareCap x r v ∧
      ∀ n, ∀ᵐ k ∂volume, S.wave n v k ≠ 0 →
        (freeTotal c.hbar k).1 ≤ c.mass*a ∧ ∀ i, frequency c (k i) < (a^4)⁻¹ := by
  have hMass : 0 < c.mass := reached_prefix_mass_pos
  have hBoth (n : ℕ) : ∀ᵐ k ∂volume, x.F.wave n v k ≠ 0 →
      (freeTotal c.hbar k).1 ≤ c.mass*a ∧ ∀ i, c.mass*frequency c (k i) ≤ h := by
    filter_upwards [hLeg n,outgoing_bounded_energy_support hv n] with k hk hE hn
    refine ⟨hE hn, fun i => ?_⟩
    rw [mass_mul_frequency]
    exact le_of_not_gt fun hi => hn (hk ⟨i,hi⟩)
  constructor
  · intro n
    filter_upwards [hBoth n] with k hk σ hσ
    obtain ⟨hd,hi⟩ := hk (fun he => hσ (congrFun he σ))
    have hSum : ∑ i, frequency c (k i) ≤ a := by
      apply (mul_le_mul_iff_right₀ hMass).mp
      rw [Finset.mul_sum]
      simp only [mass_mul_frequency]
      rwa [freeTotal_time] at hd
    apply (mul_lt_mul_iff_right₀ hMass).mp
    calc
      _ ≤ h * ∑ i, frequency c (k i) := by
        rw [Finset.mul_sum,Finset.mul_sum]
        apply Finset.sum_le_sum
        intro i _
        rw [pow_two,← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hi i)
          (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
      _ < _ := (mul_le_mul_of_nonneg_left hSum hh).trans_lt hr
  · intro n
    have h := hBoth n
    rw [hF] at h
    filter_upwards [h] with k hk hn
    obtain ⟨hd,hi⟩ := hk hn
    exact ⟨hd,fun i => (mul_lt_mul_iff_right₀ hMass).mp ((hi i).trans_lt ha)⟩

/-- Fixed positive margins for the two discarded maps, on a growing
ordinary energy interval independent of the soft column. -/
theorem soft_fixes (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (P Q : Unitary x.H x.H) {r : ℝ} (hr : 0 < r)
    (hP : ∀ v, QG.Scalar.Integration.SquareCap x r v → P v = v)
    (hQ : ∀ {a : ℝ}, 1 ≤ a → ∀ v : x.H.E,
      (∀ n, ∀ᵐ k ∂volume, S.wave n v k ≠ 0 →
        (freeTotal c.hbar k).1 ≤ c.mass*a ∧ ∀ i, frequency c (k i) < (a^4)⁻¹) → Q v = v) :
    ∀ᶠ L : ℝ in atTop, ∀ v : x.H.E, RareReturnLegCap x (L^(-(1/16 : ℝ))) v →
      boundedEnergy x (c.mass * L^(1/128:ℝ)) v → P v = v ∧ Q v = v := by
  have hMass : 0 < c.mass := reached_prefix_mass_pos
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 7/128)).eventually
      (gt_mem_nhds (mul_pos hMass (sq_pos_of_pos hr))),
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1/32)).eventually
      (gt_mem_nhds hMass)] with L hL hSq hLeg
  intro v hv hCap
  have hL₀ := zero_lt_one.trans_le hL
  obtain ⟨h₁,h₂⟩ := soft_square_outer S hF (r := r) (Real.rpow_nonneg hL₀.le _)
    (a := L^(1/128:ℝ)) (h := L^(-(1/16 : ℝ))) (by
      rw [← Real.rpow_add hL₀, show -(1/16)+(1/128 : ℝ) = -(7/128) by norm_num]
      exact hSq) (by
      rw [← div_eq_mul_inv,lt_div_iff₀ (by positivity),
        ← Real.rpow_mul_natCast hL₀.le,← Real.rpow_add hL₀,
        show -(1/16)+(1/128:ℝ)*↑(4:ℕ) = -(1/32) by norm_num]
      exact hLeg) hv hCap
  exact ⟨hP v h₁,hQ (Real.one_le_rpow hL (by norm_num)) v h₂⟩

end QG.Scalar.Dynamics.Radiation
