import QG.Scalar.Fields.Newton.Profiles.NewtonPulseShell
import QG.Scalar.Fields.Newton.Activation.NewtonReadingEnergy

/-! The cancelling pulse at unit incident energy using an off-window approximation. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Dynamics.Einstein

open QG.ScalarModel QG.Boson QG.Recognition QG.Scalar.Scattering QG.Scalar.Fields
open QG.Canonical QG.Canonical.RadialDelay QG.Spectral

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

private theorem opening_pulse_energy_read {c : Constants} {f : Amp}
    (hE : Amplitude (toEnergy c f)) :
    (pairAmp f (weightAmp (legEnergy c) f)).re = normAmp (toEnergy c f)^2 / c.mass := by
  have hWeight : newtonPulledWeight 1 c.mass (fun k => c.hbar * ‖k‖) = legEnergy c := by
    funext k
    simp [newtonPulledWeight, legEnergy]
  simpa only [newtonReading, hWeight, div_eq_mul_inv, one_mul, mul_comm] using
    (newton_reading_energy hE (L := 1) zero_lt_one c.mass)

variable {c : Constants} {x : Realized c} {pack : Packets x}
    {collision : CollisionData} {F : Factors x} (R : RadialProduct.Data pack collision F)
    {a ζ : ℝ} {C : ℕ → Op x.H}
    {A : CellRegion.Data x R.d.windows R.V.blocks.a R.V.blocks.trialPower}
    {D : TrialShellBounds x.F.energy C a ζ}
    (T : QG.Scalar.Integration.RegisteredShellFineTrial (d := R.d) (V := R.V) A D)
    (S : Sectors x.H)

/-- On a unit-energy displaced input with a sufficiently close off-window
approximation, the pulse and applied flat energy have the first graph bounds. -/
theorem opening_unit_pulse (hFree : x.F = S.fock c.hbar) (hFlat : R.upper.fit.flat = T.joint)
    (hC : ∀ j, C j * A.active = C j)
    (hSpatial : ∀ j B, MeasurableSet B → Commute (C j) (x.F.charge.P (Prod.snd ⁻¹' B)))
    (hζ : ζ ≤ 1/200) {K : ℝ} (hK : 0 < K)
    (hTransfer : ∀ j, TrialTransferUp x.F.energy (C j) (K * Real.sqrt ((2:ℝ)^j))) :
    ∀ᶠ L : ℝ in atTop,
      ∀ {f : Amp}, Amplitude f → (∀ m, Amplitude (weightAmp (labelWeight m) f)) →
        Amplitude (toEnergy c f) → normAmp (toEnergy c f)^2 = 1 →
        normAmp (weightAmp (labelWeight 4) f) ≤ L^(1/4 : ℝ) →
        normAmp (weightAmp (labelWeight 17) f) ≤ L^(1/4 : ℝ) →
        ∀ {v : x.H.E} {N : ℝ}, (S.fock c.hbar).energy.graphBound 16 v N →
        let u := S.scaling L (S.displacement (L • f) v)
        (∃ y, ‖u-y‖ ≤ (L^12)⁻¹*N ∧
          ∀ n, ∀ᵐ k ∂volume, S.wave n y k ≠ 0 → k ∉ windowSet c R.d.windows n) →
        ‖R.pulse.apply u - u‖ ≤ (L^10)⁻¹ * N ∧
          ∀ {w}, Graph D.operator u w →
          ∃ y, Graph (R.upper.fit.flat.mult fun p => (p.1 : ℂ)) (R.pulse.apply u) y ∧
            ‖y - w‖ ≤ 2 * (L^4)⁻¹ * N := by
  have hm : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  let b := 1/(2*c.mass)
  have hb : 0 < b := by dsimp only [b]; positivity
  obtain ⟨B,hB,hCost⟩ := newton_flat_cost T hC hSpatial hζ hK hTransfer 6
  obtain ⟨A₀,hA₀,hPower⟩ := newton_pulse_power R
  obtain ⟨M,hM,hDisp⟩ := newton_pulse_displacement c S
  filter_upwards [newton_pulse_inverse c S hb, eventually_ge_atTop (2:ℝ),
    eventually_ge_atTop (2*A₀*M), eventually_ge_atTop B] with L hInverse hL hRate hLarge
  intro f hf hfW hE hUnit h₄ h₁₇ v N hv u hApprox
  obtain ⟨z,hz,hzN⟩ := hv
  have hN : 0 ≤ N := (norm_nonneg z).trans hzN
  have hL₁ : 1 ≤ L := (by norm_num : (1:ℝ) ≤ 2).trans hL
  have hL₀ := zero_lt_one.trans_le hL₁
  obtain ⟨y,hy,hyOff⟩ := hApprox
  have hFix : R.pulse.apply y = y := by
    apply rareReturn_outgoing_pulse_fixes_off_windows R.pulse
    rw [hFree]
    exact fun n => (hyOff n).mono fun _ hk hWin => not_not.mp fun hn => hk hn hWin
  let d := R.pulse.apply u-u
  have hPulseNorm : ‖d‖ ≤ 2*(L^12)⁻¹*N := calc
    _ ≤ ‖R.pulse.apply u-y‖+‖y-u‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ = 2*‖u-y‖ := by
      have h := (R.pulse.apply.norm_map (u-y))
      rw [map_sub,hFix] at h
      rw [h,norm_sub_rev y u,two_mul]
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hy (by norm_num)
  have hPulse10 : ‖d‖ ≤ (L^10)⁻¹*N := calc
    _ ≤ 2*(L^12)⁻¹*N := hPulseNorm
    _ ≤ L^2*(L^12)⁻¹*N := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hL.trans (le_self_pow₀ hL₁ (by decide))) (by positivity)) hN
    _ = _ := by field_simp [hL₀.ne']
  obtain ⟨z₂,hz₂,hz₂N⟩ := powerMono (S.energyScale c.quantum).nonnegative
    (by norm_num : (2:ℝ) ≤ 16) hz
  have hSecond : x.F.energy.graphBound 2 u (M*L^3*N) := by
    rw [hFree]
    obtain ⟨w,hw,hwN⟩ := hDisp L hL₁ hf (hfW 4) h₄ hz₂
    exact ⟨w,hw,hwN.trans (mul_le_mul_of_nonneg_left (hz₂N.trans hzN) (by positivity))⟩
  obtain ⟨z',hz',hz'N⟩ := hSecond
  obtain ⟨t,ht,htN⟩ := hPower hz'
  have htNorm : ‖t‖ ≤ (L^4)⁻¹*N := by
    apply le_of_sq_le_sq _ (by positivity)
    calc
      _ ≤ A₀*‖d‖*‖z'‖ := htN
      _ ≤ A₀*(2*(L^12)⁻¹*N)*(M*L^3*N) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hPulseNorm hA₀) hz'N (norm_nonneg _) (by positivity)
      _ = (2*A₀*M)*((L^9)⁻¹*N^2) := by field_simp [hL₀.ne']
      _ ≤ L*((L^9)⁻¹*N^2) := mul_le_mul_of_nonneg_right hRate (by positivity)
      _ = ((L^4)⁻¹*N)^2 := by field_simp [hL₀.ne']
  have htFlat := newton_pulse_outside R u t ht
  refine ⟨hPulse10,?_⟩
  intro w hw
  have hMin : 2*b ≤ (pairAmp f (weightAmp (legEnergy c) f)).re := by
    rw [opening_pulse_energy_read hE,hUnit]
    dsimp only [b]
    have hbEq : 2 * (1 / (2 * c.mass)) = 1 / c.mass := by field_simp [hm.ne']
    exact hbEq.le
  obtain ⟨k,hk,hkN⟩ := hInverse hf hfW hMin h₁₇ hz
  rw [← hFree] at hk
  obtain ⟨y',hy',hy'N⟩ := hCost hw hk
  rw [← hFlat] at hy'
  let E := R.upper.fit.flat.mult fun p => (p.1:ℂ)
  have hGraph : Graph E (R.pulse.apply u-u+u) (t+y') :=
    graphMem.mpr (E.graph.add_mem (graphMem.mp htFlat) (graphMem.mp hy'))
  rw [sub_add_cancel] at hGraph
  have hFlatRate : B*(L^5)⁻¹ ≤ (L^4)⁻¹ := calc
    _ ≤ L*(L^5)⁻¹ := mul_le_mul_of_nonneg_right hLarge (by positivity)
    _ = _ := by field_simp [hL₀.ne']
  have hYBound : ‖y'-w‖ ≤ (L^4)⁻¹*N := calc
    _ ≤ B*‖k‖ := hy'N
    _ ≤ B*((L^5)⁻¹*N) := mul_le_mul_of_nonneg_left
      (hkN.trans (mul_le_mul_of_nonneg_left hzN (by positivity))) hB
    _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hFlatRate hN
  refine ⟨t+y',hGraph,?_⟩
  rw [add_sub_assoc,two_mul,add_mul]
  exact (norm_add_le _ _).trans (add_le_add htNorm hYBound)

end QG.Scalar.Dynamics.Einstein
