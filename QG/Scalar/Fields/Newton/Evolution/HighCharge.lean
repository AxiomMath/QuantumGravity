import QG.Scalar.Fields.Newton.Evolution.HighSpatial
import QG.Scalar.Dynamics.Einstein.Transport.OrbitLabBand
import QG.Scalar.Dynamics.Radiation.LocalEvolution.LargeBroadWaveCuts

/-! A simultaneous free energy and momentum cut of the laboratory column. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Canonical QG.Spectral QG.Scalar.Dynamics.Radiation
open QG.Scalar.Dynamics.Einstein (OrbitLabels orbit_lab_band)
open Scattering.RadialRegistration (base)
open private high_coordinate_broad high_spatial_centre from QG.Scalar.Fields.Newton.Evolution.HighSpatial
open private broad_amplitude_of_smooth from QG.Scalar.Dynamics.Radiation.Shares.LargeBroadDensity
open private newton_projection_compl from QG.Scalar.Fields.Newton.Cubic.NewtonCellTransport

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000

private theorem high_charge_moment {c : Constants} {L R D : ℕ → ℝ}
    {v : ℕ → completedHilbert.E} {y : ℕ → Amp}
    (hL : Tendsto L atTop atTop) (hy : OrbitLabels c L y)
    (h : BroadInputs (base c) L R D v) (m : ℕ) :
    ∃ K ≥ (0 : ℝ), ∀ᶠ n in atTop,
      let u : completedHilbert.E :=
        pulseLabFrame (base c) completedSectors (L n) (L n • toAmp c (y n)) (v n)
      let P := L n • flux (y n)
      ∃ z, Graph ((completedSectors.fock c.hbar).charge.mult fun p => (‖p.2-P‖ : ℂ)^m) u z ∧
        ‖z‖ ≤ K * D n * (R n)^m := by
  obtain ⟨C, hC, hCoord⟩ := high_coordinate_broad c m
  obtain ⟨M, hM, hWeight⟩ := hy.bounded
  let K := (1+C*M (m+2))^m
  have hK : 0 ≤ K := pow_nonneg (add_nonneg zero_le_one (mul_nonneg hC (hM _))) m
  refine ⟨3^m * (3*K) * 2, by positivity, ?_⟩
  filter_upwards [hL.eventually_ge_atTop 1, hy.smooth, hWeight, h.2 m]
    with n hl smooth weight incident
  intro u P
  obtain ⟨e, he, heN⟩ := incident
  let a := completedSectors.displacement (L n • toAmp c (y n)) (v n)
  have hc (j : Fin 3) : ∃ z,
      Graph ((completedSectors.fock c.hbar).charge.mult fun p => ((p.2 j-P j : ℝ) : ℂ)^m) u z ∧
        ‖z‖ ≤ K * ‖e‖ := by
    let g (t : ℝ) : ℂ := ((t-P j : ℝ) : ℂ)^m
    obtain ⟨z, hz, hzN⟩ := hCoord j hl smooth.1 smooth.2
      (show Graph ((completedSectors.fock c.hbar).energy.power m) (v n) e from he)
    refine ⟨completedSectors.scaling (L n) z,
      newton_spatial_scaling c completedSectors j (zero_lt_one.trans_le hl)
        (g := g) (by unfold g; fun_prop) a z ?_, ?_⟩
    · have hP : P j = L n * flux (y n) j := rfl
      dsimp only [g]
      rw [hP, ← high_spatial_centre c (broad_amplitude_of_smooth smooth.1) j]
      exact hz
    · rw [LinearIsometryEquiv.norm_map]
      exact hzN.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀
        (add_nonneg zero_le_one (mul_nonneg hC (Real.sqrt_nonneg _)))
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left (weight (m+2)) hC)) m) (norm_nonneg _))
  choose z hz hzN using hc
  obtain ⟨t, ht, htN⟩ := newton_spatial_norm (completedSectors.fock c.hbar).charge P m u z hz
  refine ⟨t, ht, htN.trans ?_⟩
  calc
    _ ≤ (3:ℝ)^m * ∑ _j : Fin 3, K * ‖e‖ :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hzN j) (by positivity)
    _ = 3^m * (3*K) * ‖e‖ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
      ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left heN (by positivity)).trans_eq (by ring)

private theorem high_charge_projection {H : Hilbert} (A : Spectral H Four)
    {P : Space3} {b : ℝ} (hb : 0 < b) (m : ℕ) {u z : H.E}
    (hz : Graph (A.mult fun p => (‖p.2-P‖ : ℂ)^m) u z) :
    ‖A.P {p | b < ‖p.2-P‖} u‖ ≤ (b^m)⁻¹ * ‖z‖ := by
  let J : Set Four := {p | b < ‖p.2-P‖}
  let f (p : Four) : ℂ := (‖p.2-P‖ : ℂ)^m
  have hJ : MeasurableSet J := measurableSet_lt measurable_const (measurable_snd.sub_const _).norm
  have hf : Measurable f := by unfold f; fun_prop
  have hbM := pow_pos hb m
  obtain ⟨s, hs, hsN⟩ := graphOfDomination (indBB hJ).1 hf hz (inv_nonneg.mpr hbM.le)
    (Eventually.of_forall fun p => by
      by_cases hp : p ∈ J
      · change b < ‖p.2-P‖ at hp
        rw [show ind J p = 1 by simp [ind, J, hp], norm_one]
        dsimp only [f]
        rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
          ← div_eq_inv_mul, le_div_iff₀ hbM, one_mul]
        exact pow_le_pow_left₀ hb.le hp.le m
      · rw [show ind J p = 0 by simp [ind, hp], norm_zero]
        positivity)
  simpa only [graphUnique hs (graphBounded A (indBB hJ) u), boundedInd A hJ] using hsN

/-- A single column in the closed joint charge band approximates the
unpulsed laboratory input to every fixed inverse power of its scale. -/
theorem high_charge_cut {c : Constants} {L R D : ℕ → ℝ}
    {v : ℕ → completedHilbert.E} {y : ℕ → Amp}
    (hL : Tendsto L atTop atTop) (hy : OrbitLabels c L y)
    (h : BroadInputs (base c) L R D v) (k : ℕ) :
    ∀ᶠ n in atTop,
      let u : completedHilbert.E :=
        pulseLabFrame (base c) completedSectors (L n) (L n • toAmp c (y n)) (v n)
      let d := L n * xNorm 0 (y n)^2
      let P := L n • flux (y n)
      ∃ z : completedHilbert.E, ‖u-z‖ ≤ (L n^k)⁻¹*D n ∧ ‖z‖ ≤ D n ∧
        ∀ m, ∀ᵐ q ∂volume, (base c).F.wave m z q ≠ 0 →
          |(freeTotal c.hbar q).1-d| ≤ L n^(9/10:ℝ) ∧
          ‖(freeTotal c.hbar q).2-P‖ ≤ L n^(9/10:ℝ) := by
  let m := 3*(k+2)
  obtain ⟨C, _, hMoment⟩ := high_charge_moment hL hy h m
  have hp : (0 : ℝ) < ((k+1:ℕ):ℝ) := by positivity
  filter_upwards [hMoment, orbit_lab_band hL hy h hp, h.1, hL.eventually_ge_atTop 2, hL.eventually_ge_atTop C]
    with n hMoment hBand hRange hl hC
  intro u d P
  let l := L n
  let b := l^(9/10:ℝ)
  let E := (completedSectors.fock c.hbar).charge
  let S : Set Four := {p | ‖p.2-P‖ ≤ b}
  let I := Icc (d-b) (d+b)
  let ε := (l^(k+1))⁻¹*D n
  have hS : MeasurableSet S := measurableSet_le (measurable_snd.sub_const _).norm measurable_const
  have hI : MeasurableSet I := measurableSet_Icc
  have hl₁ : 1 ≤ l := (by norm_num : (1:ℝ) ≤ 2).trans hl
  have hl₀ := zero_lt_one.trans_le hl₁
  have hb := Real.rpow_pos_of_pos hl₀ (9/10:ℝ)
  have hD := (norm_nonneg _).trans hRange.2.2
  have hε : 0 ≤ ε := mul_nonneg (inv_nonneg.mpr (pow_nonneg hl₀.le _)) hD
  obtain ⟨s, hs, hsN⟩ := hMoment
  obtain ⟨t, ht, htN, htFixed⟩ := hBand
  have ht' : ‖u-t‖ ≤ ε := by
    simpa only [ε, l, Real.rpow_neg hl₀.le, Real.rpow_natCast] using ht
  have hContract (w : completedHilbert.E) : ‖E.P S w‖ ≤ ‖w‖ :=
    Events.contract ⟨E.P, E.unit, E.symm, E.inter⟩ hS w
  have hRemove : u-E.P S u = E.P Sᶜ u := by
    rw [sub_eq_iff_eq_add, add_comm]
    exact (newton_projection_compl E hS u).symm
  have hOutside : ‖E.P Sᶜ u‖ ≤ ε := by
    have hSet : Sᶜ = {p | b < ‖p.2-P‖} := by ext p; simp [S, not_le]
    have hRatio : R n / b ≤ l^(-(49/100:ℝ)) := by
      dsimp only [b]
      rw [show -(49/100:ℝ) = 41/100-9/10 by norm_num, Real.rpow_sub hl₀]
      exact div_le_div_of_nonneg_right hRange.2.1 hb.le
    have hExp : 1-(49/100:ℝ)*(m:ℝ) ≤ -((k+1:ℕ):ℝ) := by
      dsimp only [m]
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) k]
    rw [hSet]
    calc
      _ ≤ (b^m)⁻¹ * ‖s‖ := high_charge_projection E hb m hs
      _ ≤ (b^m)⁻¹ * (l * D n * (R n)^m) := by
        exact mul_le_mul_of_nonneg_left (hsN.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hC hD) (pow_nonneg (zero_le_one.trans hRange.1) _))) (by positivity)
      _ = l * (R n/b)^m * D n := by rw [div_pow, div_eq_mul_inv]; ring
      _ ≤ l * (l^(-(49/100:ℝ)))^m * D n := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (div_nonneg (zero_le_one.trans hRange.1) hb.le) hRatio m) hl₀.le) hD
      _ = l^(1-(49/100:ℝ)*(m:ℝ)) * D n := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hl₀.le, mul_comm l, ← Real.rpow_add_one hl₀.ne']
        congr 2
        ring
      _ ≤ l^(-((k+1:ℕ):ℝ)) * D n :=
        mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hl₁ hExp) hD
      _ = ε := by rw [Real.rpow_neg hl₀.le, Real.rpow_natCast]
  refine ⟨E.P S t, ?_, (hContract t).trans htN, ?_⟩
  · calc
      _ ≤ ‖u-E.P S u‖ + ‖E.P S u-E.P S t‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ ε+ε := by rw [hRemove, ← map_sub]; exact add_le_add hOutside ((hContract _).trans ht')
      _ = 2*ε := by ring
      _ ≤ l*ε := mul_le_mul_of_nonneg_right hl hε
      _ = (L n^k)⁻¹*D n := by dsimp only [ε,l]; rw [pow_succ]; field_simp
  · intro i
    filter_upwards [(completedSectors.fock c.hbar).particles S hS i t,
      broad_wave_band_fixed c hI htFixed i] with q hWave hTime hNZ
    change (completedSectors.fock c.hbar).wave i (E.P S t) q ≠ 0 at hNZ
    have hMem : freeTotal c.hbar q ∈ S := by
      by_contra hNot
      rw [ite_eq_right hNot] at hWave
      exact hNZ hWave
    have hNZ' : completedSectors.wave i t q ≠ 0 := by
      intro hZero
      rw [ite_eq_left hMem] at hWave
      exact hNZ (hWave.trans hZero)
    have hTime' := hTime hNZ'
    have hTime'' : d-b ≤ (freeTotal c.hbar q).1 ∧ (freeTotal c.hbar q).1 ≤ d+b := hTime'
    exact ⟨abs_le.mpr ⟨by linarith [hTime''.1], by linarith [hTime''.2]⟩, hMem⟩

end QG.Scalar.Fields
