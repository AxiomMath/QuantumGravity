import QG.Scalar.Fields.Newton.Cubic.NewtonRayRest
import QG.Scalar.Laboratory.NewtonCellPhase
import QG.Scalar.Laboratory.NewtonEntranceEscape
import QG.Scalar.Laboratory.NewtonRadialExit
import QG.Scalar.Laboratory.NewtonRestSpatial

/-! Uniform signed flight on a calibrated rest ray without a fitted entrance energy. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Laboratory

open ScalarModel Boson Fields Recognition QG.Spectral
open QG.Scalar.Geometry (ShortSignedEntrance)

set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {c : Constants} {x : Realized c} {F : Factors x}
    {pack : Packets x} {collision : CollisionData}

private theorem radial_low_norm (hF : Assigned x F) (r : ℝ) (v u : x.H.E) :
    ‖x.F.energy.P (Iic r) (F.radial u)‖ ≤ ‖x.D.energy.P (Iic r) v‖ + ‖v - F.particle u‖ := by
  have hMap : x.energyMap (F.particle u) = F.radial u := by
    rw [hF.1, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.symm_apply_apply]
  let ev : Events x.H ℝ :=
    ⟨x.D.energy.P, x.D.energy.unit, x.D.energy.symm, x.D.energy.inter⟩
  rw [← hMap, ← sharpReturn_energy_transport x _ measurableSet_Iic, x.energyMap.norm_map]
  exact (norm_le_norm_add_norm_sub (ev.P (Iic r) v) (ev.P (Iic r) (F.particle u))).trans
    (add_le_add le_rfl (by
      rw [← map_sub]
      exact ev.contract measurableSet_Iic _))

/-- Only the bounded temporal evolution of the fitted clock enters the
comparison. The norm and graph tolerances are taken after fixing the
strength and the signed date. -/
def NewtonTrialExit (R : Canonical.RadialProduct.Data pack collision F)
    (e : Canonical.Background x) (A : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (z : Label) (t : ℝ) : Prop :=
  ∀ δ > (0 : ℝ), ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L,
    ∃ (Y : Amp) (v : x.H.E) (q : ℂ),
      X 6 Y ∧ Amplitude (toAmp c Y) ∧ xNorm 6 (Y - e.flow (energyData c z) t) ≤ δ^2 ∧
      (S.fock c.hbar).energy.graphBound 1 v (L * δ^2) ∧ ‖q‖ = 1 ∧
      ‖R.upper.fit.flat.bounded (fun p => forward c.hbar (L*t) p.1)
          (R.pulse.apply (newtonParticleEntry F A S B L z S.vac)) -
        q • R.pulse.apply (newtonRegularFrame F A S hL (toAmp c Y) v)‖ ≤ δ

variable (R : Canonical.RadialProduct.Data pack collision F)
    (hF : Assigned x F) (w : Field x) (e : Canonical.Background x) (A : Shear c)
    (S : Sectors x.H) (B : WhiteBasis) (hx : x.θ.boundary = A.boundary S B)
    (inv₁ : PathFirstInverse x) (inverse : PathInverse x) {J : ℝ}
    (hp : Canonical.BH.protectedCentres w e J) (hl : NewtonLowSquare F S J)

include hF hx hp hl

section First
include inv₁

/-- In each of the seven calibrated trials the scalar replacement holds
uniformly over the full signed interval. The spatial graph and true low
projection are estimated on the initial column. -/
theorem newton_rest_flight_first {p q f : Test} {E : TT} {z h : Label}
    (hz : NewtonTrial p q f E z h) (hc : calibrationData p q f E) {a : ℝ} (ha : 0 < a)
    {T : History → Tangent} {ρ τ : ℝ} (he : ShortSignedEntrance e T (a • z) ρ τ) :
    ∀ ε > (0 : ℝ), ∀ᶠ L : ℝ in atTop, ∀ t : ℝ, |t| ≤ τ →
      let u := newtonParticleEntry F A S B L (a • z) S.vac
      let U := R.pulse.apply.symm.trans F.radial
      ‖x.F.free (L*t) (F.radial u) -
        U (R.upper.fit.flat.bounded (fun p => forward c.hbar (L*t) p.1) (R.pulse.apply u))‖ ≤ ε := by
  let Z := a • z
  have hFree : x.F = S.fock c.hbar := by
    change x.θ.boundary.fock = _
    rw [hx]
    rfl
  have hGood : Canonical.GoodFamily e ((fun u : Label => [(u, (0 : ℝ))]) '' {Z}) := by
    rw [image_singleton]
    exact he.singleton 0 (by simpa only [abs_zero] using he.horizon.1)
  have hEntry := newton_unplaced_launch hF w e A S B hx hp hl {Z} isCompact_singleton hGood 1
  obtain ⟨K, hK, r₀, _, hPhase⟩ := newton_cell_phase R
  have hSpatial := newton_rest_spatial R A S B hFree (hz.momentum3 a) (fun _ => S.vac)
    (Eventually.of_forall fun _ =>
      ⟨S.vac, relativeEntry_vacuum_joint_graph S c.hbar _, S.vac_norm.le⟩)
  have hLow := newton_launch_escape_first hF w A S B hx inv₁ hz hc ha
  have hInv : Tendsto (fun L : ℝ => L⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hTail : Tendsto (fun L : ℝ => L^(-(3/16):ℝ)) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop (by norm_num : 0 < (3/16:ℝ))
  have hTotal := (((hInv.mul_const τ).add (hLow.add hInv)).add hTail).const_mul K
  simp only [zero_mul, add_zero, mul_zero] at hTotal
  intro ε hε
  filter_upwards [eventually_gt_atTop (0 : ℝ), hEntry, hSpatial, hTotal.eventually_le_const hε,
    (tendsto_rpow_atTop (show 0 < (1/4:ℝ) by norm_num)).eventually_ge_atTop r₀]
    with L hL hUnplaced hSpatial hSmall hLarge t ht
  intro u U
  obtain ⟨k, hk, hkN⟩ := hSpatial
  let r := L^(1/4:ℝ)
  have hP := hPhase hLarge (L*t) (R.pulse.apply u) k hk
  have hU : U (R.pulse.apply u) = F.radial u := by
    rw [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.symm_apply_apply]
  have hu : ‖R.pulse.apply u‖ = 1 := by
    simp only [u, LinearIsometryEquiv.norm_map, S.vac_norm]
  have hClock : |L*t| / r^8 ≤ L⁻¹ * τ := by
    have hr : r^8 = L^2 := by
      dsimp only [r]
      rw [← Real.rpow_mul_natCast hL.le, show (1/4:ℝ) * (↑(8:ℕ)) = 2 by norm_num, Real.rpow_two]
    rw [abs_mul, abs_of_pos hL, hr, show L * |t| / L^2 = L⁻¹ * |t| by field_simp]
    exact mul_le_mul_of_nonneg_left ht (inv_nonneg.mpr hL.le)
  have hCut : ‖x.F.energy.P (Iic r) (F.radial u)‖ ≤
      ‖x.D.energy.P (Iic r) (launch w Z L)‖ + L⁻¹ :=
    (radial_low_norm hF r (launch w Z L) u).trans
      (add_le_add le_rfl (by
        have h := hUnplaced Z rfl
        rw [pow_one] at h
        exact h))
  have hSpatialSmall : ‖k‖ / r ≤ L^(-(3/16):ℝ) := by
    apply (div_le_div_of_nonneg_right hkN (show 0 ≤ r by dsimp [r]; positivity)).trans_eq
    rw [show r = L^(1/4:ℝ) by rfl, ← Real.rpow_sub hL]
    norm_num
  dsimp only at hP
  rw [hU, hu, mul_one] at hP
  exact hP.trans ((mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add hClock hCut) hSpatialSmall) hK).trans hSmall)

/-- A trial exit for each setting suffices for the physical readings.
Use the matching pulse at both ends of the same trial evolution. -/
theorem newton_low_fit_of_trial_exit_first {T : History → Tangent} {ρ : ℝ}
    (fit : NewtonTrialFits e T ρ (fun z _ => NewtonTrialExit R e A S B z)) :
    NewtonTrialFits e T ρ (NewtonLowEnergyFit w e S) := by
  apply newton_low_fit_of_radial_exit hF w e A S B hx hp hl
  intro p q f E hc
  filter_upwards [fit p q f E hc] with y hy ha ht z h hz he
  intro δ hδ
  have hδ' := half_pos hδ
  have hFlight := newton_rest_flight_first R hF w e A S B hx inv₁ hp hl hz hc ha he
  filter_upwards [hFlight _ hδ', hy ha ht z h hz he _ hδ'] with L hWait hTest hL
  obtain ⟨Y, v, q, hY, hu, hFit, ⟨s, hs, hsN⟩, hq, hComp⟩ := hTest hL
  have hSq := pow_le_pow_left₀ hδ'.le (half_le_self hδ.le) 2
  refine ⟨Y, v, q, hY, hu, hFit.trans hSq,
    ⟨s, hs, hsN.trans (mul_le_mul_of_nonneg_left hSq hL.le)⟩, hq, ?_⟩
  have hClose := hWait y.2 (by rw [abs_of_pos ht])
  let U := R.pulse.apply.symm.trans F.radial
  rw [← U.norm_map] at hComp
  rw [map_sub, map_smul, show ∀ u, U (R.pulse.apply u) = F.radial u from
    fun _ => by rw [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.symm_apply_apply]] at hComp
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add hClose hComp).trans_eq (add_halves δ))

end First

include inverse

theorem newton_rest_flight {p q f : Test} {E : TT} {z h : Label}
    (hz : NewtonTrial p q f E z h) (hc : calibrationData p q f E) {a : ℝ} (ha : 0 < a)
    {T : History → Tangent} {ρ τ : ℝ} (he : ShortSignedEntrance e T (a • z) ρ τ) :
    ∀ ε > (0 : ℝ), ∀ᶠ L : ℝ in atTop, ∀ t : ℝ, |t| ≤ τ →
      let u := newtonParticleEntry F A S B L (a • z) S.vac
      let U := R.pulse.apply.symm.trans F.radial
      ‖x.F.free (L*t) (F.radial u) -
        U (R.upper.fit.flat.bounded (fun p => forward c.hbar (L*t) p.1) (R.pulse.apply u))‖ ≤ ε :=
  newton_rest_flight_first R hF w e A S B hx inverse.first hp hl hz hc ha he

theorem newton_low_fit_of_trial_exit {T : History → Tangent} {ρ : ℝ}
    (fit : NewtonTrialFits e T ρ (fun z _ => NewtonTrialExit R e A S B z)) :
    NewtonTrialFits e T ρ (NewtonLowEnergyFit w e S) :=
  newton_low_fit_of_trial_exit_first R hF w e A S B hx inverse.first hp hl fit

end QG.Scalar.Laboratory
