import QG.Scalar.Fields.Newton.Evolution.HighInactiveCut
import QG.Scalar.Fields.Newton.Evolution.HighPulseFixed
import QG.Scalar.Fields.Newton.Readings.HighFreeBand
import QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftEnergy
import QG.Scalar.Dynamics.Radiation.Shares.SharpBroadShareScale

/-! The raw radial time insertion in the angular miss. The trial is
exactly free on the cut column. The free graph order two and one order
of radial transport pay for returning to the original column. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Scattering Canonical QG.Spectral QG.Scalar.Dynamics.Radiation
open RadialRegistration (base before)
open QG.Scalar.Integration.RegisteredContinuation (ChosenTrial)
open private high_band_width from QG.Scalar.Fields.Newton.Readings.HighFreeBand
open private softEnergy_transfer softEnergy_capped_raw
  from QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftEnergy
open private softBand_cap_power from QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftBand
open private share_xNorm_zero_le_one from QG.Scalar.Dynamics.Radiation.Shares.SharpBroadShareScale

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096

variable {c : Constants} {A : CollisionData} (S : RadialRegistration.Selection c A)
    {bits : ℕ → ℕ} {ℓ : ℕ → ℝ} {C₀ : ℝ} (trial : ChosenTrial S.fit completedSectors bits ℓ C₀)
    {σ : Comparison completedHilbert} {pack : Packets (before c σ)} {F : Factors (before c σ)}
    (R₀ : RadialProduct.Data pack A F)

private theorem high_inactive_events (hFlat : R₀.upper.fit.flat = S.fit.flat)
    {v : S.core.fullSignedRealization.H.E} (hv : S.fit.region.active v = 0) (s : Set Four)
    (hs : MeasurableSet s) : R₀.upper.fit.flat.P s v = (before c σ).F.charge.P s v := by
  rw [hFlat]
  have h := DFunLike.congr_fun (S.fit.outside s hs) v
  let Q := 1 - S.fit.region.active
  have hQ : Q v = v := by
    change v - S.fit.region.active v = v
    rw [hv, sub_zero]
  change S.fit.flat.P s (Q v) = (before c σ).F.charge.P s (Q v) at h
  rwa [hQ] at h

private theorem high_inactive_radius :
    ∀ᶠ l : ℝ in atTop, ∀ d, l^(99/100:ℝ)/4 ≤ d →
      0 < d ∧ ∀ k : ℕ, ((d/2)^(2*k))⁻¹ ≤ (l^k)⁻¹ := by
  filter_upwards [eventually_ge_atTop (1:ℝ), high_band_width] with l hl hw d hd
  have hl₀ := zero_lt_one.trans_le hl
  have hd₀ : 0 < d := lt_of_lt_of_le (by positivity) hd
  refine ⟨hd₀, fun k => ?_⟩
  have h₂ : l ≤ (d/2)^2 := calc
    l = l^(1:ℝ) := (Real.rpow_one _).symm
    _ ≤ l^((9/10:ℝ)*↑(2:ℕ)) := Real.rpow_le_rpow_of_exponent_le hl (by norm_num)
    _ = (l^(9/10:ℝ))^2 := Real.rpow_mul_natCast hl₀.le _ _
    _ ≤ _ := pow_le_pow_left₀ (by positivity) (hw d hd).1 _
  rw [pow_mul]
  exact inv_anti₀ (pow_pos hl₀ _) (pow_le_pow_left₀ hl₀.le h₂ k)

private theorem high_inactive_price {l K C H D : ℝ} (hl : 0 < l)
    (hH : 0 ≤ H) (hD : 0 ≤ D) (hLarge : 2*K+C*Real.sqrt (H+50) ≤ l) (k : ℕ) :
    K * (l^(k+1))⁻¹ * (2*D) +
      C * Real.sqrt (((l^(2*(k+2)))⁻¹*D) * (H*D*l^2+50*D*l^2)) ≤ (l^k)⁻¹ * D := by
  have hEq : ((l^(2*(k+2)))⁻¹*D) * (H*D*l^2+50*D*l^2) =
      (H+50) * ((l^(k+1))⁻¹*D)^2 := by
    rw [show 2*(k+2) = (k+1)*2+2 by omega, pow_add, pow_mul]
    field_simp
  rw [hEq, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  calc
    _ = (2*K+C*Real.sqrt (H+50)) * ((l^(k+1))⁻¹*D) := by ring
    _ ≤ l * ((l^(k+1))⁻¹*D) := mul_le_mul_of_nonneg_right hLarge (by positivity)
    _ = _ := by rw [pow_succ]; field_simp

include trial in
/-- The installed graph differs from the free one by every inverse
power on the whole high angular miss, including broad energy balls. -/
theorem high_inactive_graph (hFlat : R₀.upper.fit.flat = S.fit.flat)
    (hW : R₀.d.windows = S.design.windows)
    (hOrder : QG.Scalar.Integration.PowerOrderOn (before c σ).F.energy F.radial univ 1 1)
    {L R D : ℕ → ℝ} {v : ℕ → completedHilbert.E} {y : ℕ → Amp}
    (hL : Tendsto L atTop atTop) (hy : BroadLabels c L y)
    (hI : BroadIntervals c S.design.windows L y) (h : BroadInputs (base c) L R D v) (k : ℕ) :
    ∀ᶠ n in atTop, let d := L n * xNorm 0 (y n)^2
      let u : completedHilbert.E :=
        pulseLabFrame (base c) completedSectors (L n) (L n • toAmp c (y n)) (v n)
      L n^(99/100:ℝ)/4 ≤ d → d - ‖L n • flux (y n)‖ ≤ L n^(95/100:ℝ) →
      ∃ w e : (before c σ).H.E, Graph (before c σ).F.energy.operator u w ∧
        Graph (before c σ).F.energy.operator (F.radial u) (F.radial w + e) ∧
        ‖e‖ ≤ (L n^k)⁻¹ * D n := by
  obtain ⟨K,hK,hRadial⟩ := high_inactive_fixed_radial R₀ (2*(k+1))
  obtain ⟨C,_,hTransfer⟩ := softEnergy_transfer (x := before c σ) F.radial hOrder
  obtain ⟨H,hH,hMoment⟩ := h.moment completedSectors rfl hL hy.centre 2
  filter_upwards [high_inactive_cut S trial hL hy hI h (2*(k+2)), hMoment, h.1,
    hL.eventually high_inactive_radius, hL.eventually_ge_atTop 1,
    hL.eventually_ge_atTop (2*K+C*Real.sqrt (H+50)), hy.smooth,
    hy.small.eventually_le_const one_pos] with n hCut hMoment hv hRadius hl hLarge hValid hSmall
  intro d u hd hGap
  have hl₀ := zero_lt_one.trans_le hl
  have hD := (norm_nonneg _).trans hv.2.2
  obtain ⟨hd₀,hInv⟩ := hRadius d hd
  obtain ⟨z,hNear,hzN,hzA,hzB,hzW⟩ := hCut hd hGap
  have hzCap : boundedEnergy (base c) (2*d) z := by
    let E := (base c).F.energy
    change E.P (Iic (2*d)) z = z
    calc
      _ = (E.P (Iic (2*d)) * E.P (Icc (d/2) (2*d))) z := by
        change _ = E.P _ (E.P _ z)
        rw [hzB]
      _ = _ := by
        rw [← E.inter _ _ measurableSet_Iic measurableSet_Icc,
          inter_eq_right.mpr (fun _ h => h.2)]
        exact hzB
  have hCap : 1 + 2*d ≤ 5*L n := by
    have h₁ := (share_xNorm_zero_le_one (hValid.1 0) (hValid.1 1)).trans hSmall
    have h₂ := (pow_le_pow_left₀ (Real.sqrt_nonneg _) h₁ 2).trans_eq (one_pow _)
    have h₃ : d ≤ L n := mul_le_of_le_one_right hl₀.le h₂
    linarith only [hl,h₃]
  have hzPower : (base c).F.energy.graphBound 2 z (50*D n*L n^2) := by
    obtain ⟨a,ha,haN⟩ := softBand_cap_power (by positivity) hCap 2 hzCap
    norm_num only [Nat.cast_ofNat] at ha
    refine ⟨a,ha,haN.trans ?_⟩
    exact (mul_le_mul_of_nonneg_right hzN (sq_nonneg _)).trans_eq (by ring)
  obtain ⟨w,hw⟩ := softEnergy_capped_raw (by positivity) hzCap
  rw [← hW] at hzW
  obtain ⟨g,hg,hgN⟩ := hRadial d hd₀ z w (high_inactive_events S R₀ hFlat hzA) hzB hw hzW
  have hg' : Graph (base c).F.energy.operator (F.radial z) (F.radial w + (g-F.radial w)) := by
    rwa [add_sub_cancel]
  norm_num only [Nat.cast_ofNat] at hMoment
  obtain ⟨w',e,hw',he,heN⟩ := hTransfer hw hg' hMoment hzPower hNear
  refine ⟨w',e,hw',he,heN.trans ?_⟩
  apply le_trans _ (high_inactive_price hl₀ hH hD hLarge k)
  apply add_le_add_left
  exact hgN.trans (mul_le_mul (mul_le_mul_of_nonneg_left (hInv (k+1)) hK)
    hzN (norm_nonneg _) (by positivity))

end QG.Scalar.Fields
