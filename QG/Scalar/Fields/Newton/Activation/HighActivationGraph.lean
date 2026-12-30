import QG.Scalar.Fields.Newton.Readings.HighFreeBand
import QG.Scalar.Fields.Newton.Activation.NewtonActivationGraph
import QG.Scalar.Dynamics.Einstein.Transport.OrbitExcluded
import QG.Scalar.Dynamics.Radiation.LocalEvolution.LargeBroadWaveCuts

/-! The smooth activation can be placed on either side of the Taylor
mass gate on broad columns with a sufficiently high moving centre. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Scattering Canonical Canonical.RadialDelay QG.Spectral
open Scattering.RadialRegistration (base)
open QG.Scalar.Dynamics.Einstein QG.Scalar.Dynamics.Radiation
open private orbit_lab_legs from QG.Scalar.Dynamics.Einstein.Transport.OrbitLabCut
open private activation_comparison from QG.Scalar.Fields.Newton.Activation.NewtonActivationGraph
open private high_band_width from QG.Scalar.Fields.Newton.Readings.HighFreeBand

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000

/-- The broad laboratory energy band and leg cap force occupation at
least five. The count projection preserves both window exclusions. -/
theorem high_activation_graph {c : Constants} {M : UpperMesh}
    (design : Design c M) (F : CellRegion.Profiles) {a : ℝ} (ha : 0 < a) (start : ℝ)
    {L R D : ℕ → ℝ} {v : ℕ → completedHilbert.E} {y : ℕ → Amp}
    (hL : Tendsto L atTop atTop) (hy : OrbitLabels c L y)
    (hI : BroadIntervals c design.windows L y) (h : BroadInputs (base c) L R D v)
    (k : ℕ) :
    ∀ᶠ n in atTop,
      let d := L n * xNorm 0 (y n)^2
      (L n)^(99/100:ℝ)/4 ≤ d →
      let u := pulseLabFrame (base c) completedSectors (L n) (L n • toAmp c (y n)) (v n)
      ∀ (i : ℕ) {zeta : ℝ → ℝ} (hzeta : Measurable zeta) {σ : ℝ},
        0 < σ → σ ≤ c.mass * a / 16 → ∀ {cut : Space3 → ℝ} (hcut : Measurable cut),
          let S₀ := QG.Scalar.Laboratory.faceFockSectors (base c).F
          let G := movingOrderedWait_strongGuard S₀ design F a start i zeta hzeta
          let G' := newtonActivation S₀ design F a i zeta hzeta
          let A := movingOrderedWaitMassGate (base c) i σ hcut (movingOrderedWaitTaylorMassProfile c a)
            movingOrderedWaitHardCapProfile
          ‖(A*G) u - (A*G') u‖ ≤ (L n^k)⁻¹ * D n ∧
          ‖(G*A) u - (G'*A) u‖ ≤ (L n^k)⁻¹ * D n := by
  let p : ℕ := k+1
  have hp : 0 < (p : ℝ) := by dsimp [p]; positivity
  have hGrowth := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 9/10)).eventually_gt_atTop 4
  filter_upwards [hL.eventually_ge_atTop 1, hL.eventually_ge_atTop (7*(2*(2/a))),
    hL.eventually hGrowth, hL.eventually high_band_width,
    hy.excluded hL hI h start hp, orbit_lab_legs completedSectors rfl hL hy h p hp,
    orbit_lab_band hL hy h hp] with n hl hCost hLarge hWidth hExcluded hLegs hBand
  intro d hHigh u
  change completedHilbert.E at u
  let l := L n
  let ε := l^(-(p : ℝ)) * D n
  have hl₀ : 0 < l := zero_lt_one.trans_le hl
  obtain ⟨b, hb, hbSupport⟩ := hExcluded
  obtain ⟨w, hw, hwNorm, hwLegs⟩ := hLegs
  obtain ⟨z, hz, _, hzBand⟩ := hBand
  have hD : 0 ≤ D n := (norm_nonneg _).trans hwNorm
  let I := Icc (d-l^(9/10:ℝ)) (d+l^(9/10:ℝ))
  let E : Op completedHilbert := (base c).F.energy.P I
  have hMeas : MeasurableSet I := measurableSet_Icc
  have hE := broad_wave_energy c hMeas
  obtain ⟨hNearE, _, hWaveE⟩ := hE.join hw hz (broad_wave_band_fixed c hMeas hzBand)
  have hLegPrice : l^(-(57/100):ℝ) ≤ 1 := by
    simpa only [Real.rpow_zero] using
      Real.rpow_le_rpow_of_exponent_le hl (show (-(57/100):ℝ) ≤ 0 by norm_num)
  have hWidth' : l^(9/10:ℝ) ≤ d/2 := (hWidth d hHigh).1
  have hLower : 4*l^(-(57/100):ℝ) < d-l^(9/10:ℝ) := by
    change 4 < l^(9/10:ℝ) at hLarge
    linarith only [hLegPrice, hWidth', hLarge]
  have hOccupation : ∀ m, ∀ᵐ q ∂volume, completedSectors.wave m (E w) q ≠ 0 → 5 ≤ m := by
    intro m
    filter_upwards [hWaveE m, hwLegs m] with q hEnergy hLeg hn
    obtain ⟨hIn, hwNZ⟩ := hEnergy hn
    by_contra hSmall
    have hm : (m:ℝ) ≤ 4 := by exact_mod_cast (show m ≤ 4 by omega)
    have hSum : (freeTotal c.hbar q).1 ≤ (m:ℝ)*l^(-(57/100):ℝ) := by
      rw [freeTotal_time]
      calc
        _ ≤ ∑ _ : Fin m, l^(-(57/100):ℝ) := Finset.sum_le_sum fun j _ =>
          le_of_not_gt fun hj => hwNZ (hLeg ⟨j, hj⟩)
        _ = _ := by simp
    exact hLower.not_ge (hIn.1.trans (hSum.trans
      (mul_le_mul_of_nonneg_right hm (Real.rpow_nonneg hl₀.le _))))
  let N : Op completedHilbert := (base c).F.number.P (Ici 5)
  have hN : BroadWaveMask (fun m _ => 5 ≤ m) N := by
    refine ⟨(fromSpectral (base c).F.number).toEvents.contract measurableSet_Ici, fun w m => ?_⟩
    change ∀ᵐ q ∂volume, (5 ≤ m → (base c).F.wave m (N w) q = (base c).F.wave m w q) ∧
      (¬ 5 ≤ m → (base c).F.wave m (N w) q = 0)
    have hCount : (m:ℝ) ∈ Ici (5:ℝ) ↔ (5:ℕ) ≤ m := by rw [mem_Ici]; norm_cast
    filter_upwards [(base c).F.count (Ici (5:ℝ)) measurableSet_Ici m w] with q hq
    exact ⟨fun hm => hq.trans (ite_eq_left (hCount.mpr hm)),
      fun hm => hq.trans (ite_eq_right fun hMem => hm (hCount.mp hMem))⟩
  obtain ⟨hNear, _, hWave⟩ := hN.join hb hNearE hOccupation
  have hSupport : ∀ m, ∀ᵐ q ∂volume, (base c).F.wave m (N b) q ≠ 0 →
      q ∉ windowSet c design.windows m ∧ ¬CellRegion.carrier c design.windows start q ∧ 5 ≤ m := by
    intro m
    filter_upwards [hWave m, hbSupport m] with q hWave hbSupport hn
    obtain ⟨hCount, hbNZ⟩ := hWave hn
    exact ⟨fun hWin => hbSupport hbNZ (Or.inl hWin),
      fun hCar => hbSupport hbNZ (Or.inr hCar), hCount⟩
  have hTail : ‖u-N b‖ ≤ 7*ε := by
    change ‖u-N b‖ ≤ ε+2*(ε+2*ε) at hNear
    exact hNear.trans_eq (by ring)
  have hPrice : 2*(2/a)*‖u-N b‖ ≤ (l^k)⁻¹ * D n := calc
    _ ≤ 2*(2/a)*(7*ε) := mul_le_mul_of_nonneg_left hTail (by positivity)
    _ = (7*(2*(2/a)))*ε := by ring
    _ ≤ l*ε := mul_le_mul_of_nonneg_right hCost (by positivity)
    _ = _ := by
      dsimp only [ε]
      rw [Real.rpow_neg hl₀.le, Real.rpow_natCast, show p = k+1 by rfl, pow_succ]
      field_simp
  intro i zeta hzeta σ hσ hστ cut hcut S₀ G G' A
  obtain ⟨hRight, hLeft⟩ := newtonActivation_massGate_eq (base c) design F ha start i zeta hzeta
    hσ hστ hcut (N b) hSupport
  have hG : ‖G‖ ≤ 1 := movingOrderedWait_strongGuard_norm S₀ design F a start i zeta hzeta
  have hG' : ‖G'‖ ≤ 1 := newtonActivation_norm S₀ design F a i zeta hzeta
  have hA : ‖A‖ ≤ 2/a := (movingOrderedWaitTaylorMassGate_spec (base c) i ha hσ hστ hcut).2.1
  have hNorm {T : Op (base c).H} (hT : ‖T‖ ≤ 1) : ‖A*T‖ ≤ 2/a ∧ ‖T*A‖ ≤ 2/a :=
    ⟨(norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hT).trans hA),
      (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hT).trans hA)⟩
  exact ⟨(activation_comparison (hNorm hG).1 (hNorm hG').1 hRight).trans hPrice,
    (activation_comparison (hNorm hG).2 (hNorm hG').2 hLeft).trans hPrice⟩

end QG.Scalar.Fields
