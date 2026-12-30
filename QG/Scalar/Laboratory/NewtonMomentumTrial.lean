import QG.Scalar.Fields.Newton.Cubic.NewtonRayRest
import QG.Scalar.Laboratory.NewtonEscapeSensor
import QG.Scalar.Laboratory.NewtonMomentumInterpolation
import QG.Scalar.Laboratory.NewtonMomentumPower
import QG.Scalar.Laboratory.NewtonMomentumRetained
import QG.Scalar.Laboratory.NewtonOpeningBills
import QG.Scalar.Laboratory.NewtonRestSpatial
import QG.Scalar.Laboratory.Paths.PathMomentumValue

/-! A nearby trial column is enough for the measured value and the four path prices. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Laboratory

open ScalarModel Boson Fields Recognition QG.Spectral
open private momentum3_eq_zero_of_fst_eq_zero from QG.Scalar.Fields.Newton.Cubic.NewtonRayRest
open private momentum_shift_zero from QG.Scalar.Laboratory.NewtonEscapeSensor
open private newton_small_ray from QG.Scalar.Laboratory.NewtonOpeningBills

set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {c : Constants} {x : Realized c} {F : Factors x}
    {pack : Packets x} {collision : CollisionData}

/-- Fix the scalar before the incident family. Only a comparison column
needs to lie in the domain of the temporal trial generator. -/
def NewtonMomentumTrial (R : Canonical.RadialProduct.Data pack collision F)
    (A : Shear c) (S : Sectors x.H) (B : WhiteBasis) : Prop :=
  ∀ p : Test, HasCompactSupport p → p ≠ 0 → ∀ᶠ a : ℝ in 𝓝[>] 0,
    let z := a • momentumPulse p
    ∃ d : ℝ → ℝ, Tendsto d atTop (𝓝 (x.Q.cutoff.chart.energy z)) ∧
      ∀ v : ℝ → x.H.E, (∀ L, v L ∈ S.annularSpan c.hbar) →
        (∀ j : ℕ, ∀ᶠ L : ℝ in atTop, (S.jointEnergy c.hbar 1).graphBound j (v L) 1) →
        ∃ C ≥ (0 : ℝ), ∀ᶠ L : ℝ in atTop,
          let u := newtonParticleEntry F A S B L z (v L)
          ∃ w y, ‖R.pulse.apply u - w‖ ≤ C * L^(-(7/8) : ℝ) ∧
            Graph (R.upper.fit.flat.mult fun p => ((p.1 - L*d L : ℝ) : ℂ)) w y ∧
            ‖y‖ ≤ C * L^(1/8 : ℝ)

private theorem momentum_comparison_price {L C K : ℝ} (hL : 1 ≤ L)
    (hK : 0 ≤ K) {a b g : ℝ} (ha : a ≤ C * L^(-(7/8) : ℝ)) (hb : b ≤ C * L^(1/8 : ℝ))
    (hg : g ≤ L^(1/16 : ℝ)) :
    L⁻¹ + (2 * a + b / L) ≤ (1 + 3*C) * L^(-(7/8) : ℝ) ∧
    K + (L * a + b + g) ≤ (K + 2*C + 1) * L^(1/8 : ℝ) := by
  have hL₀ := zero_lt_one.trans_le hL
  have hPower : L * L^(-(7/8) : ℝ) = L^(1/8 : ℝ) := by
    conv_lhs => lhs; rw [← Real.rpow_one L]
    rw [← Real.rpow_add hL₀]
    norm_num
  have hInv : L⁻¹ ≤ L^(-(7/8) : ℝ) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
  have hDiv : b / L ≤ C * L^(-(7/8) : ℝ) := by
    rw [div_le_iff₀ hL₀]
    exact hb.trans_eq (by rw [← hPower]; ring)
  have hMul : L * a ≤ C * L^(1/8 : ℝ) :=
    (mul_le_mul_of_nonneg_left ha hL₀.le).trans_eq (by rw [← hPower]; ring)
  have hSpatial : g ≤ L^(1/8 : ℝ) :=
    hg.trans (Real.rpow_le_rpow_of_exponent_le hL (by norm_num))
  have hConst := le_mul_of_one_le_right hK (Real.one_le_rpow hL (by norm_num : (0:ℝ) ≤ 1/8))
  exact ⟨by linarith only [hInv, ha, hDiv], by linarith only [hConst, hMul, hb, hSpatial]⟩

/-- At a pure momentum load the chart momentum vanishes. Restrict the
pulsed vector on the temporal axis, carry it through the radial map,
and interpolate on the actual placed vector, using its own order 16. -/
theorem NewtonMomentumTrial.value_of_power {R : Canonical.RadialProduct.Data pack collision F}
    {A : Shear c} {S : Sectors x.H} {B : WhiteBasis} (trial : NewtonMomentumTrial R A S B)
    (hf : Assigned x F) (w : Field x)
    (e : Canonical.Background x) (hx : x.θ.boundary = A.boundary S B)
    {J : ℝ} (hp : Canonical.BH.protectedCentres w e J) (hl : NewtonLowSquare F S J)
    (power : ∀ z : Label, commutingShift z = 0 →
      Canonical.GoodFamily e ((fun b : Label => [(b, (0 : ℝ))]) '' {z}) →
      ∀ v : ℝ → x.H.E,
        (∀ j : ℕ, ∀ᶠ L : ℝ in atTop, (S.jointEnergy c.hbar 1).graphBound j (v L) 1) →
        ∃ C ≥ (0 : ℝ), ∀ᶠ L : ℝ in atTop, x.D.energy.graphBound 16
          (w.W (L • dilate L (amplitude c.hbar z)) (x.J (S.scaling L (v L)))) (C * L^16)) :
    MomentumValue w S := by
  have hFree : x.F = S.fock c.hbar := by
    change x.θ.boundary.fock = _
    rw [hx]
    rfl
  obtain ⟨K, hK, retain⟩ := newton_momentum_retained R
  intro p hc hn
  filter_upwards [trial p hc hn, newton_small_ray (e := e) (momentumPulse p),
    self_mem_nhdsWithin] with a htrial hsmall ha
  intro z
  have hComm : commutingShift z = 0 := by
    have hz : z = momentumPulse (a • p) := by simp [z, momentumPulse]
    rw [hz, momentum_shift_zero]
  have hP : momentum3 z = 0 :=
    momentum3_eq_zero_of_fst_eq_zero (by simp [z, momentumPulse])
  have hz : z ≠ 0 := smul_ne_zero (show 0 < a from ha).ne' fun he =>
    hn (congrArg (fun b : Label => b.2.2) he)
  have hGood : Canonical.GoodFamily e ((fun b : Label => [(b, (0 : ℝ))]) '' {z}) := by
    simpa only [image_singleton, smul_zero, add_zero] using
      newton_opening_strict_family e z 0 {0} isCompact_singleton
        (fun _ _ => by simpa only [smul_zero, add_zero] using hsmall.2)
  have hPos := x.Q.cutoff.chart.positive z hsmall.1
  have hE : 0 < x.Q.cutoff.chart.energy z :=
    lt_of_le_of_ne ((norm_nonneg _).trans hPos.1) (fun h => hz (hPos.2 h.symm))
  obtain ⟨d, hd, test⟩ := htrial
  refine ⟨d, hd, ?_⟩
  intro v hv hOrders
  obtain ⟨C, _, close⟩ := test v hv hOrders
  obtain ⟨M, hM, hPower⟩ := power z hComm hGood v hOrders
  let N := max M (max (1 + 3*C) (K + 2*C + 1))
  have hN : 0 ≤ N := hM.trans (le_max_left _ _)
  let D := x.Q.cutoff.chart.energy z + 1
  have hD : x.Q.cutoff.chart.energy z < D := lt_add_one _
  have interp := newton_momentum_interpolation x.D.energy x.D.positive hN (hE.trans hD).le
  have face := newton_unplaced_error hf w e A S B hx hp hl {z} isCompact_singleton hGood 1
  have space := newton_rest_spatial R A S B hFree hP v (by simpa only [Nat.cast_one] using hOrders 1)
  filter_upwards [close, space, face, interp, hOrders 4, hPower, eventually_ge_atTop (1:ℝ),
    hd.eventually_le_const hD, hd.eventually_const_le hE]
    with L hTrial hSpace hFace hInterp h₄ h₁₆ hL hDL hdL
  intro u
  have hL₀ := zero_lt_one.trans_le hL
  let b := newtonParticleEntry F A S B L z (v L)
  obtain ⟨r, hr, hrN⟩ := h₄
  have hPower : x.D.energy.graphBound 16 u (N * L^16) := by
    obtain ⟨s, hs, hsN⟩ := h₁₆
    exact ⟨s, hs, hsN.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))⟩
  have hFace' : ‖x.energyMap u - F.radial b‖ ≤ L⁻¹ := by
    have hMap : x.energyMap (F.particle b) = F.radial b := by
      rw [hf.1, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.symm_apply_apply]
    rw [← hMap, ← map_sub, x.energyMap.norm_map]
    have h := hFace z rfl (v L) r (by norm_num; exact hr)
    rw [pow_one] at h
    exact h.trans (mul_le_of_le_one_right (by positivity) hrN)
  obtain ⟨w', y, hNear, hy, hyN⟩ := hTrial
  obtain ⟨k, hk, hkN⟩ := hSpace
  have hA := mul_nonneg hL₀.le hdL
  obtain ⟨w₁, y₁, hDist, hGraph, hPrice⟩ := retain hA hL₀ b w' y k hy hk
  obtain ⟨err, cost⟩ := momentum_comparison_price hL hK hNear hyN hkN
  have hb : ‖b‖ ≤ 1 := by
    rw [LinearIsometryEquiv.norm_map]
    exact (powerExpansive (S.joint_nonnegative c.quantum zero_le_one) (by norm_num) hr).trans hrN
  have hPhys : Graph x.D.energy.operator (x.energyMap.symm w₁) (x.energyMap.symm y₁) := by
    apply (transportGraph (sharpReturn_energy_transport x) freqMeas _ _).mpr
    rwa [x.energyMap.apply_symm_apply, x.energyMap.apply_symm_apply]
  refine hInterp hA (by rw [mul_comm D]; exact mul_le_mul_of_nonneg_left hDL hL₀.le)
    hPower (v := x.energyMap.symm w₁) ?_ hPhys ?_
  · rw [← x.energyMap.norm_map, map_sub, x.energyMap.apply_symm_apply]
    exact (norm_sub_le_norm_sub_add_norm_sub _ (F.radial b) _).trans
      ((add_le_add hFace' hDist).trans (err.trans (mul_le_mul_of_nonneg_right
        ((le_max_left _ _).trans (le_max_right _ _)) (by positivity))))
  · rw [← Complex.coe_smul, ← map_smul, ← map_sub, x.energyMap.symm.norm_map, Complex.coe_smul]
    exact hPrice.trans ((add_le_add (mul_le_of_le_one_right hK hb) le_rfl).trans
      (cost.trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _))
        (by positivity))))

theorem NewtonMomentumTrial.value_forward {R : Canonical.RadialProduct.Data pack collision F}
    {A : Shear c} {S : Sectors x.H} {B : WhiteBasis} (trial : NewtonMomentumTrial R A S B)
    (hf : Assigned x F) (ho : PathForward x 16) (w : Field x)
    (e : Canonical.Background x) (hx : x.θ.boundary = A.boundary S B)
    {J : ℝ} (hp : Canonical.BH.protectedCentres w e J) (hl : NewtonLowSquare F S J) :
    MomentumValue w S := by
  apply trial.value_of_power hf w e hx hp hl
  intro z hComm _ v hOrders
  obtain ⟨M, hM, power⟩ := newton_momentum_power_forward w S A B hx z hComm 16 ho
  refine ⟨M, hM, ?_⟩
  filter_upwards [hOrders 16, eventually_ge_atTop (1:ℝ)] with L h₁₆ hL
  obtain ⟨r, hr, hrN⟩ := h₁₆
  obtain ⟨s, hs, hsN⟩ := power hL (v L) r hr
  exact ⟨s, hs, hsN.trans (mul_le_of_le_one_right (by positivity) hrN)⟩

theorem NewtonMomentumTrial.value {R : Canonical.RadialProduct.Data pack collision F}
    {A : Shear c} {S : Sectors x.H} {B : WhiteBasis} (trial : NewtonMomentumTrial R A S B)
    (hf : Assigned x F) (ho : QG.Scalar.Integration.RegisteredCutOrders x) (w : Field x)
    (e : Canonical.Background x) (hx : x.θ.boundary = A.boundary S B)
    {J : ℝ} (hp : Canonical.BH.protectedCentres w e J) (hl : NewtonLowSquare F S J) :
    MomentumValue w S :=
  trial.value_forward hf (ho.forward 16 (by norm_num)) w e hx hp hl

end QG.Scalar.Laboratory
