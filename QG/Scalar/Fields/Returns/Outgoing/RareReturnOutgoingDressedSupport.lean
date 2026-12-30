import QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingClockSoftWeight
import QG.Scalar.Fields.Returns.Closing.RareReturnClosingClockLowerSupport
import QG.Scalar.Fields.Returns.Gap.RareReturnReachedRadialCarry

/-! Transport of the first-kick one-leg ceiling through the actual
incident cap, prefix, two colours, outer factor and lower radial cap. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Scattering QG.Spectral
open private closing_lower_choose_blocks
  from QG.Scalar.Fields.Returns.Closing.RareReturnClosingClockLowerSupport
open private closing_number_exterior_wave closing_lower_cap_erases
  from QG.Scalar.Fields.Returns.Closing.RareReturnClosingClockLowerCompensated
open private outer_projection_compl from QG.Scalar.Fields.Returns.Closing.RareReturnOuterBoundaryStone
open private reached_projection_contract from QG.Scalar.Fields.Returns.Gap.RareReturnReachedRadialCarry

variable {c : Constants} {H : Hilbert}

private theorem outgoing_leg_cap (S : Sectors H) (r : ℝ) (v : H.E) :
    let N := relativeEntry_countBandNumber {k : Space3 | ‖k‖ ∈ Ioi r}
      (measurableSet_Ioi.preimage continuous_norm.measurable)
    (N.spectral S).P (Iio 1) v = v ↔
      ∀ n, ∀ᵐ k ∂volume, (∃ j : Fin n, r < ‖k j‖) → S.wave n v k = 0 := by
  intro N
  have h := outer_projection_compl (N.spectral S)
    (measurableSet_Iio : MeasurableSet (Iio (1 : ℝ))) v
  rw [compl_Iio] at h
  have hWave : (N.spectral S).P (Ici 1) v = 0 ↔
      ∀ n, ∀ᵐ k ∂volume, (∃ j : Fin n, r < ‖k j‖) → S.wave n v k = 0 :=
    closing_number_exterior_wave S r v
  rw [← hWave]
  change (N.spectral S).P (Iio 1) v = v ↔ (N.spectral S).P (Ici 1) v = 0
  constructor <;> intro hv <;> rw [hv] at h
  · exact add_left_cancel (h.trans (add_zero v).symm)
  · simpa only [add_zero] using h

set_option maxHeartbeats 1300000 in
/-- With an input momentum ceiling `1/a`, the actual two colours and
the two spectral caps yield the ceiling (a^{-1+\kappa}). The auxiliary
scale (a) can depend on the incident dyad. -/
theorem rareReturn_outgoing_dressing_soft {N : ℕ} (C : WickVertexCubeFamily N)
    (ramp : WickShellRamp) {ρ : ℝ → ℝ} (windows : SplittingWindows N c)
    (hd : 25 ≤ windows.d) (S : Sectors H) (Z P O : Unitary H H)
    (hZ : windows.Rotation C ramp ρ S Z) {d dMax b₀ edge κ : ℝ}
    (hdMax : d ≤ dMax) (hb₀ : b₀ < edge) (hκ : 0 < κ) (hκ₁ : κ < 1)
    (hPrefix : ∀ v, (S.fock c.hbar).energy.P (Iic dMax) v = v → P v = v)
    (hOuter : ∀ v, (S.fock c.hbar).energy.P (Iic b₀) v = v → O v = v) :
    ∀ᶠ a in atTop, ∀ u : H.E,
      (∀ n, ∀ᵐ k ∂volume, (∃ j : Fin n, 1/a < ‖k j‖) → S.wave n u k = 0) →
      let E := (S.fock c.hbar).energy
      let z := E.P (Iic b₀) (O (Z (P (E.P (Iic d) u))))
      E.P (Iio edge) z = z ∧
        ‖z‖ ≤ ‖u‖ ∧
        ∀ n, ∀ᵐ k ∂volume, (∃ j : Fin n, a^(-1+κ) < ‖k j‖) → S.wave n z k = 0 := by
  obtain ⟨U,W,V,hU,hW,hV,rfl⟩ := hZ
  let ε := κ/4
  have hε : 0 < ε := by dsimp only [ε]; positivity
  have hε₁ : ε < 1 := by dsimp only [ε]; linarith
  have hGrow := tendsto_rpow_atTop hε
  filter_upwards [eventually_ge_atTop (1 : ℝ), closing_lower_choose_blocks hε hε₁,
    hGrow.eventually_ge_atTop 6] with a ha hChoose hSix
  obtain ⟨K₀,K₁,hK₀,hK₁,hNest,hLower,hUpper⟩ := hChoose
  intro u hInput E z
  let h (K : ℕ) := 6/(2 : ℝ)^(K*K)
  let band (K : ℕ) := {k : Space3 | ‖k‖ ∈ Ioi (h K)}
  have hMeas (K : ℕ) : MeasurableSet (band K) :=
    measurableSet_Ioi.preimage continuous_norm.measurable
  let B (K : ℕ) := relativeEntry_countBandNumber (band K) (hMeas K)
  let J (K : ℕ) := ((B K).spectral S).P (Iio 1)
  let v := E.P (Iic d) u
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
  have hCap (K : ℕ) (d' : ℝ) (w : H.E) : J K (E.P (Iic d') w) = E.P (Iic d') (J K w) := by
    change ((B K).spectral S).P (Iio 1) (E.P (Iic d') w) =
      E.P (Iic d') (((B K).spectral S).P (Iio 1) w)
    rw [← boundedInd _ measurableSet_Iio, ← boundedInd E measurableSet_Iic]
    exact wickVertexDyadic_energyShell_commute S c.hbar (B K) (indBB measurableSet_Iio)
      (indBB measurableSet_Iic) w
  have hv : J K₀ v = v := by
    dsimp only [v]
    rw [hCap, hVacu]
  have hSub : band K₁ ⊆ band K₀ := by
    have hr : h K₀ ≤ h K₁ := div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul hNest hNest))
    exact fun _ hk => hr.trans_lt hk
  have hGap₀ := rareReturn_closing_colour_radial_gap windows hd 0 K₀ hK₀
  have hGap₁ := rareReturn_closing_colour_radial_gap windows hd 1 K₁ hK₁
  have hPres₀ := (rareReturn_closing_colour_soft_window C ramp ρ windows S 0 K₀
    measurableSet_Ioi (U 0) (W 0) (V 0) hGap₀.1 hGap₀.2 (hU 0) (hW 0) (hV 0)).1 1 v
  have hPres₁ := (rareReturn_closing_colour_soft_window C ramp ρ windows S 1 K₁
    measurableSet_Ioi (U 1) (W 1) (V 1) hGap₁.1 hGap₁.2 (hU 1) (hW 1) (hV 1)).1 1 (V 0 1 v)
  have hFix₀ : J K₀ (V 0 1 v) = V 0 1 v := hPres₀.trans (congrArg (V 0 1) hv)
  have hAbsorb : J K₁ (J K₀ (V 0 1 v)) = J K₀ (V 0 1 v) :=
    DFunLike.congr_fun (wickVertexDyadic_annularVacuum_absorb S (hMeas K₁) (hMeas K₀) hSub).1
      (V 0 1 v)
  rw [hFix₀] at hAbsorb
  let q := V 1 1 (V 0 1 v)
  have hq : J K₁ q = q := hPres₁.trans (congrArg (V 1 1) hAbsorb)
  have hPrefixFix : E.P (Iic dMax) v = v :=
    DFunLike.congr_fun (wickVertexDyadic_windowAbsorb E hdMax).1 u
  have hz : z = E.P (Iic b₀) q := by
    change E.P (Iic b₀) (O (V 1 1 (V 0 1 (P v)))) = E.P (Iic b₀) q
    rw [hPrefix v hPrefixFix]
    exact closing_lower_cap_erases S c.hbar O b₀ hOuter q
  have hJz : J K₁ z = z := by rw [hz,hCap,hq]
  have hCeiling : h K₁ ≤ a^(-1+κ) := by
    calc
      _ ≤ a^ε / (2 : ℝ)^(K₁*K₁) := div_le_div_of_nonneg_right hSix (by positivity)
      _ ≤ a^ε / a^(1-3*ε) :=
        div_le_div_of_nonneg_left (Real.rpow_nonneg ha₀.le _) (Real.rpow_pos_of_pos ha₀ _) hLower
      _ = _ := by rw [← Real.rpow_sub ha₀]; congr 1; dsimp only [ε]; ring
  refine ⟨?_, ?_, fun n => ((outgoing_leg_cap S (h K₁) z).mp hJz n).mono ?_⟩
  · rw [hz]
    change (E.P (Iio edge) * E.P (Iic b₀)) q = _
    have hSub' : Iic b₀ ⊆ Iio edge := fun _ ht => mem_Iio.mpr ((mem_Iic.mp ht).trans_lt hb₀)
    rw [← E.inter _ _ measurableSet_Iio measurableSet_Iic, inter_eq_right.mpr hSub']
  · rw [hz]
    refine (reached_projection_contract E measurableSet_Iic q).trans ?_
    rw [show q = V 1 1 (V 0 1 v) from rfl, (V 1 1).norm_map, (V 0 1).norm_map]
    exact reached_projection_contract E measurableSet_Iic u
  · intro k hk ⟨j,hj⟩
    exact hk ⟨j,hCeiling.trans_lt hj⟩

end QG.Scalar.Fields
