import QG.Scalar.Fields.Newton.Profiles.NewtonShellCompare

/-! The signed leading wait equation in the moving particle frame. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Scattering Canonical Canonical.RadialDelay QG.Spectral

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {pack : Packets x}
    {collision : CollisionData} {F : Factors x} (R : RadialProduct.Data pack collision F)
    {a ζ : ℝ} {C : ℕ → Op x.H}
    {A : CellRegion.Data x R.d.windows R.V.blocks.a R.V.blocks.trialPower}
    {D : TrialShellBounds x.F.energy C a ζ}
    (T : QG.Scalar.Integration.RegisteredShellFineTrial (d := R.d) (V := R.V) A D)
    (S : Sectors x.H)

private theorem shell_comparison_price {L N θ z t r : ℝ} (hL : 1 ≤ L)
    (hN : 0 ≤ N) (hθ : -3 ≤ θ) (hz : z ≤ L * N) (ht : t ≤ L^6 * N)
    (hr : r ≤ L^θ * N) :
    2 * (L^4)⁻¹ * z + r + (L^10)⁻¹ * t ≤ 4 * L^θ * N := by
  have hL' : 0 < L := zero_lt_one.trans_le hL
  have h₁ : (L^4)⁻¹ * L ≤ L^θ := by
    rw [← Real.rpow_natCast, ← Real.rpow_neg hL'.le, ← Real.rpow_add_one hL'.ne']
    exact Real.rpow_le_rpow_of_exponent_le hL (by norm_num; exact hθ)
  have h₂ : (L^10)⁻¹ * L^6 ≤ L^θ := by
    rw [← Real.rpow_natCast, ← Real.rpow_neg hL'.le, ← Real.rpow_natCast, ← Real.rpow_add hL']
    exact Real.rpow_le_rpow_of_exponent_le hL (by norm_num; linarith)
  calc
    _ ≤ 2 * (L^4)⁻¹ * (L*N) + L^θ * N + (L^10)⁻¹ * (L^6*N) := by gcongr
    _ = 2 * ((L^4)⁻¹ * L) * N + L^θ * N + ((L^10)⁻¹ * L^6) * N := by ring
    _ ≤ 2 * L^θ * N + L^θ * N + L^θ * N := by gcongr
    _ = _ := by ring

set_option maxHeartbeats 1300000 in
/-- At every shortened date it suffices to expand the unrounded shell
operator before the pulse. The graph price on the approximate action b
uses the signed velocity and the fluctuation Hamiltonian in one column. -/
theorem newton_shell_wait (hFree : x.F = S.fock c.hbar) (hFlat : R.upper.fit.flat = T.joint)
    (hC : ∀ j, C j * A.active = C j)
    (hSpatial : ∀ j B, MeasurableSet B → Commute (C j) (x.F.charge.P (Prod.snd ⁻¹' B)))
    (hζ : ζ ≤ 1/200) {K : ℝ} (hK : 0 < K)
    (hTransfer : ∀ j, TrialTransferUp x.F.energy (C j) (K * Real.sqrt ((2:ℝ)^j)))
    {P : Set Amp} (hP : ∀ p ∈ P, Amplitude p ∧ 0 < normAmp p)
    (hCompact : IsCompact (ampLp '' P)) :
    ∃ r > (0 : ℝ), ∀ᶠ L : ℝ in atTop, ∀ p ∈ P,
      ∀ {f : Amp}, Amplitude (toEnergy c f) → normAmp (toEnergy c f - p) ≤ r →
        Amplitude f → (∀ m, Amplitude (weightAmp (labelWeight m) f)) →
        normAmp (weightAmp (labelWeight 4) f) ≤ L^(1/4 : ℝ) →
        normAmp (weightAmp (labelWeight 17) f) ≤ L^(1/4 : ℝ) →
        ∀ (v u k : x.H.E) (d : ℝ), (S.fock c.hbar).energy.graphBound 16 v L →
        let b := (L*d) • v + L⁻¹ • (k - c.hbar • u)
        let U := (S.displacement (L • f)).trans (S.scaling L)
        let V := U.trans R.pulse.apply
        (S.fock c.hbar).energy.graphBound 16 b (L^6) →
        ∀ {w}, Graph D.operator (U v) w → ‖w - U b‖ ≤ L^(-127/64 : ℝ) →
          ∃ y, Graph (R.upper.fit.flat.mult fun p => (p.1 : ℂ)) (V v) (V y) ∧
            ‖L • (y - (L*d) • v) + c.hbar • u - k‖ ≤ L^(-31/32 : ℝ) := by
  obtain ⟨r,hr,hAll⟩ := newton_shell_compare R T S hFree hFlat hC hSpatial hζ hK hTransfer hP hCompact
  have hTop := tendsto_rpow_atTop (by norm_num : 0 < (1/64 : ℝ))
  refine ⟨r,hr,?_⟩
  filter_upwards [hAll, eventually_ge_atTop (1:ℝ), hTop.eventually_ge_atTop 4] with L hCompare hL hFour
  intro p hp f hE hClose hf hfW h₄ h₁₇ v u k d hv b U V hb w hw hwN
  have hL' : 0 < L := zero_lt_one.trans_le hL
  obtain ⟨z,hz,hzN⟩ := hv
  obtain ⟨t,ht,htN⟩ := hb
  obtain ⟨y,hy,hyN⟩ := hCompare p hp hE hClose hf hfW h₄ h₁₇ hz hw
  have hErr : ‖y - b‖ ≤ 4 * L^(-127/64 : ℝ) := by
    refine (hyN ht).trans ?_
    simpa only [mul_one] using
      shell_comparison_price (θ := -127/64) (r := ‖w - U b‖) (z := ‖z‖) (t := ‖t‖) hL zero_le_one
        (by norm_num) (by rwa [mul_one]) (by rwa [mul_one]) (by rwa [mul_one])
  have hEq : L • (y - (L*d) • v) + c.hbar • u - k = L • (y-b) := by
    unfold b
    rw [← sub_sub, smul_sub L _ (L⁻¹ • _), smul_inv_smul₀ hL'.ne']
    abel
  refine ⟨y,hy,?_⟩
  rw [hEq, norm_smul, Real.norm_of_nonneg hL'.le]
  calc
    _ ≤ L * (L^(1/64:ℝ) * L^(-127/64:ℝ)) := by
      exact mul_le_mul_of_nonneg_left
        (hErr.trans (mul_le_mul_of_nonneg_right hFour (by positivity))) hL'.le
    _ = _ := by rw [← Real.rpow_add hL', mul_comm, ← Real.rpow_add_one hL'.ne']; norm_num

end QG.Scalar.Fields
