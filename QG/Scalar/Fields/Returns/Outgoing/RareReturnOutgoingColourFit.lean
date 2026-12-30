import QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingDressedSupport
import QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingRegisteredUpper

/-! The two signed colours avoid the actual upper fit on sufficiently
soft momentum inputs, before the outer regular map. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Canonical Canonical.CellRegion Canonical.RadialDelay Scattering QG.Spectral
open private outgoing_leg_cap from QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingDressedSupport
open private closing_lower_choose_blocks from QG.Scalar.Fields.Returns.Closing.RareReturnClosingClockLowerSupport
open private delay_stage_linear_bound from QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingRegisteredUpper
open private energy_bounded_wave from QG.Boson.JointFlight

variable {c : Constants} {H : Hilbert}

set_option maxHeartbeats 1100000 in
/-- The original two-colour rotation preserves soft one-leg support
with a prescribed arbitrarily small exponent loss. The estimate does
not need a cap on the sum of the energies of the incoming legs. -/
theorem rareReturn_outgoing_colour_support {N : ℕ} (C : WickVertexCubeFamily N)
    (ramp : WickShellRamp) {ρ : ℝ → ℝ} (windows : SplittingWindows N c)
    (hd : 25 ≤ windows.d) (S : Sectors H) (Z : Unitary H H)
    (hZ : windows.Rotation C ramp ρ S Z) {κ : ℝ} (hκ : 0 < κ) (hκ₁ : κ < 1) :
    ∀ᶠ a : ℝ in atTop, ∀ u : H.E,
      (∀ n, ∀ᵐ k ∂volume, (∃ j : Fin n, 1/a < ‖k j‖) → S.wave n u k = 0) →
      ∀ n, ∀ᵐ k ∂volume, (∃ j : Fin n, a^(-1+κ) < ‖k j‖) → S.wave n (Z u) k = 0 := by
  obtain ⟨U,W,V,hU,hW,hV,rfl⟩ := hZ
  let ε := κ/4
  have hε : 0 < ε := by dsimp only [ε]; positivity
  have hε₁ : ε < 1 := by dsimp only [ε]; linarith
  have hGrow := tendsto_rpow_atTop hε
  filter_upwards [eventually_ge_atTop (1 : ℝ), closing_lower_choose_blocks hε hε₁,
    hGrow.eventually_ge_atTop 6] with a ha hChoose hSix
  obtain ⟨K₀,K₁,hK₀,hK₁,hNest,hLower,hUpper⟩ := hChoose
  intro u hInput
  let h (K : ℕ) := 6/(2 : ℝ)^(K*K)
  let band (K : ℕ) := {k : Space3 | ‖k‖ ∈ Ioi (h K)}
  have hMeas (K : ℕ) : MeasurableSet (band K) :=
    measurableSet_Ioi.preimage continuous_norm.measurable
  let B (K : ℕ) := relativeEntry_countBandNumber (band K) (hMeas K)
  let J (K : ℕ) := ((B K).spectral S).P (Iio 1)
  have ha₀ : 0 < a := zero_lt_one.trans_le ha
  have hInputCeil : 1/a ≤ h K₀ := by
    have hPower : a^(1-ε) ≤ a := by
      simpa only [Real.rpow_one] using
        (Real.rpow_le_rpow_of_exponent_le ha (show 1-ε ≤ 1 by linarith))
    calc
      _ ≤ 6/a := div_le_div_of_nonneg_right (by norm_num) ha₀.le
      _ ≤ h K₀ := div_le_div_of_nonneg_left (by norm_num) (by positivity) (hUpper.trans hPower)
  have hVacu : J K₀ u = u := (outgoing_leg_cap S (h K₀) u).mpr fun n =>
    (hInput n).mono fun k hk ⟨j,hj⟩ => hk ⟨j,hInputCeil.trans_lt hj⟩
  have hSub : band K₁ ⊆ band K₀ := by
    have hr : h K₀ ≤ h K₁ := div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul hNest hNest))
    exact fun _ hk => hr.trans_lt hk
  have hGap₀ := rareReturn_closing_colour_radial_gap windows hd 0 K₀ hK₀
  have hGap₁ := rareReturn_closing_colour_radial_gap windows hd 1 K₁ hK₁
  have hPres₀ := (rareReturn_closing_colour_soft_window C ramp ρ windows S 0 K₀
    measurableSet_Ioi (U 0) (W 0) (V 0) hGap₀.1 hGap₀.2 (hU 0) (hW 0) (hV 0)).1 1 u
  have hPres₁ := (rareReturn_closing_colour_soft_window C ramp ρ windows S 1 K₁
    measurableSet_Ioi (U 1) (W 1) (V 1) hGap₁.1 hGap₁.2 (hU 1) (hW 1) (hV 1)).1 1 (V 0 1 u)
  have hFix₀ : J K₀ (V 0 1 u) = V 0 1 u := hPres₀.trans (congrArg (V 0 1) hVacu)
  have hAbsorb : J K₁ (J K₀ (V 0 1 u)) = J K₀ (V 0 1 u) :=
    DFunLike.congr_fun (wickVertexDyadic_annularVacuum_absorb S (hMeas K₁) (hMeas K₀) hSub).1
      (V 0 1 u)
  rw [hFix₀] at hAbsorb
  let q := V 1 1 (V 0 1 u)
  have hq : J K₁ q = q := hPres₁.trans (congrArg (V 1 1) hAbsorb)
  have hCeiling : h K₁ ≤ a^(-1+κ) := by
    calc
      _ ≤ a^ε / (2 : ℝ)^(K₁*K₁) := div_le_div_of_nonneg_right hSix (by positivity)
      _ ≤ a^ε / a^(1-3*ε) :=
        div_le_div_of_nonneg_left (Real.rpow_nonneg ha₀.le _) (Real.rpow_pos_of_pos ha₀ _) hLower
      _ = _ := by rw [← Real.rpow_sub ha₀]; congr 1; dsimp only [ε]; ring
  intro n
  exact (((outgoing_leg_cap S (h K₁) q).mp hq) n).mono fun k hk ⟨j,hj⟩ =>
    hk ⟨j,hCeiling.trans_lt hj⟩

set_option maxHeartbeats 1200000 in
/-- The selected inner regular action sends the soft first-kick column
off the actual fitted source on a growing upper energy cap. The cap
exponent can be made smaller without changing the support estimate. -/
theorem rareReturn_outgoing_inner_fit_zero {N : ℕ} (C : WickVertexCubeFamily N)
    (ramp : WickShellRamp) {ρ : ℝ → ℝ} (windows : SplittingWindows N c)
    (hd : 25 ≤ windows.d) {x : Realized c} {factors : Factors x}
    {pack : Packets x} {collision : CollisionData}
    (radial : RadialProduct.Data pack collision factors)
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar) (Z : Unitary x.H x.H)
    (hZ : windows.Rotation C ramp ρ S Z) {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ ≤ 1/32) :
    ∀ᶠ L : ℝ in atTop, ∀ v : x.H.E,
      (∀ n, ∀ᵐ k ∂volume, (∃ j : Fin n, 1/L^(1/4 : ℝ) < ‖k j‖) → S.wave n v k = 0) →
      radial.upper.fit.X
        (x.F.energy.P (Icc (c.mass*radial.M.B) (c.mass*L^δ)) (Z v)) = 0 := by
  obtain ⟨D, hD, hStage⟩ := delay_stage_linear_bound radial.d.windows
  let k := 2/radial.V.blocks.a
  let G := 2*D*(1+k)*k
  have hk : 0 ≤ k := div_nonneg (by norm_num) radial.upper.fit.region.a_pos.le
  have hG : 0 ≤ G := by dsimp only [G]; positivity
  have hMass := planck_pos c
  let b (L : ℝ) := (c.hbar/c.mass)*L^(-(1/8) : ℝ)
  have hbLim : Tendsto b atTop (𝓝 0) := by
    simpa only [b, mul_zero] using (tendsto_rpow_neg_atTop (show 0 < (1/8 : ℝ) by norm_num)).const_mul (c.hbar/c.mass)
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/4)).eventually
      (rareReturn_outgoing_colour_support C ramp windows hd S Z hZ
        (κ := 1/4) (by norm_num) (by norm_num)),
    (hbLim.const_mul 8).eventually_lt_const (by simpa using radial.M.low),
    (hbLim.const_mul G).eventually_lt_const (by simp : G*0 < 1)] with L hL hSoft hFloor hGuard
  intro v hv
  let a := L^δ
  let B := (c.hbar/c.mass)*L^(-(3/16) : ℝ)
  have hL₀ := zero_lt_one.trans_le hL
  have hA : 1 ≤ a := Real.one_le_rpow hL hδ
  have hB : 0 ≤ B := by dsimp only [B]; positivity [c.quantum.le, hMass.le]
  have hExp : a^2*B ≤ b L := by
    calc
      _ = (c.hbar/c.mass)*L^(δ*2-3/16 : ℝ) := by
        dsimp only [a,B]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hL₀.le]
        push_cast
        rw [mul_comm (L^(δ*2)), mul_assoc, ← Real.rpow_add hL₀]
        congr 2
        ring
      _ ≤ b L := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hL (by linarith)) (by positivity [c.quantum.le, hMass.le])
  have hBase : B ≤ b L :=
    (le_mul_of_one_le_left hB (one_le_pow₀ hA)).trans hExp
  have hFloor' : 8*B < radial.M.B := by
    simpa only [mul_zero] using
      (mul_le_mul_of_nonneg_left hBase (by norm_num : (0:ℝ) ≤ 8)).trans_lt hFloor
  have hGuard' : 2*(radial.d.windows.stage (2*a/radial.V.blocks.a) : ℝ)*
      (2*a/radial.V.blocks.a)*B ≤ 1 := by
    rw [show 2*a/radial.V.blocks.a = k*a by dsimp only [k]; ring]
    have hAt : (radial.d.windows.stage (k*a) : ℝ) ≤ D*((1+k)*a) :=
      (hStage _ (mul_nonneg hk (zero_le_one.trans hA))).trans (by gcongr; linarith)
    calc
      _ ≤ 2*(D*((1+k)*a))*(k*a)*B := by gcongr
      _ = G*(a^2*B) := by dsimp only [G]; ring
      _ ≤ 1 := (mul_le_mul_of_nonneg_left hExp hG).trans (by simpa only [mul_zero] using hGuard.le)
  have hLeg (n : ℕ) : ∀ᵐ p ∂volume, S.wave n (Z v) p ≠ 0 →
      ∀ i, legEnergy c (p i) ≤ B := by
    filter_upwards [hSoft v hv n] with p hp hne i
    have hs : ‖p i‖ ≤ L^(-(3/16) : ℝ) := by
      by_contra! h
      apply hne
      apply hp
      refine ⟨i, ?_⟩
      rwa [← Real.rpow_mul hL₀.le, show (1/4 : ℝ)*(-1+(1/4 : ℝ)) = -(3/16 : ℝ) by norm_num]
    unfold legEnergy
    calc
      _ ≤ (c.hbar*L^(-(3/16) : ℝ))/c.mass :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hs c.quantum.le) hMass.le
      _ = B := by dsimp only [B]; ring
  let I := Icc (c.mass*radial.M.B) (c.mass*a)
  have hI : MeasurableSet I := measurableSet_Icc
  apply (rareReturn_outgoing_high_fit_fixes radial.upper.fit S hF hB hGuard' (v := x.F.energy.P I (Z v)) ?_).1
  intro n
  have hw := energy_bounded_wave S (h := c.hbar) (indBB hI) n (Z v)
  rw [boundedInd _ hI, ← hF] at hw
  filter_upwards [hw, hLeg n] with p hp hLeg' hne
  have hCut : (freeTotal c.hbar p).1 ∈ I := by
    by_contra hOut
    apply hne
    rw [hp, ind, indicator_of_notMem hOut, zero_smul]
  have hne' : S.wave n (Z v) p ≠ 0 := by
    intro h0
    exact hne (by rw [hp, h0, smul_zero])
  obtain ⟨hLo,hHi⟩ := hCut
  exact ⟨hFloor'.trans_le ((le_div_iff₀ hMass).mpr (by simpa only [mul_comm] using hLo)),
    (div_le_iff₀ hMass).mpr (by simpa only [mul_comm] using hHi), hLeg' hne'⟩

end QG.Scalar.Fields
