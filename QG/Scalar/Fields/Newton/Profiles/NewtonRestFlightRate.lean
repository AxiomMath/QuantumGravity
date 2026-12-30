import QG.Scalar.Fields.Newton.Profiles.NewtonLaunchSeparation
import QG.Scalar.Fields.Newton.Profiles.NewtonRestPhase
import QG.Scalar.Laboratory.NewtonRestFlight

/-! Quantitative comparison of the free and fitted phases on a fixed rest load. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral
open QG.Scalar.Geometry (ShortSignedEntrance)
open private radial_low_norm from QG.Scalar.Laboratory.NewtonRestFlight

set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {c : Constants} {x : Realized c} {F : Factors x}
    {pack : Packets x} {collision : CollisionData}

/-- The launch separation and cubic spatial graph give a phase comparison
at rate L^(-59/64), uniformly on the full signed interval. -/
theorem newton_rest_flight_rate (R : Canonical.RadialProduct.Data pack collision F)
    (hF : Assigned x F) (ho : QG.Scalar.Integration.RegisteredCutOrders x) (w : Field x)
    (e : Canonical.Background x) (A : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (hx : x.θ.boundary = A.boundary S B) {J : ℝ}
    (hp : Canonical.BH.protectedCentres w e J) (hl : NewtonLowSquare F S J)
    {z : Label} (hz : 0 < normAmp (energyData c z)) (hz₀ : momentum3 z = 0)
    {T : History → Tangent} {ρ τ : ℝ} (he : ShortSignedEntrance e T z ρ τ) :
    ∀ᶠ L : ℝ in atTop, ∀ t : ℝ, |t| ≤ τ →
      let u := newtonParticleEntry F A S B L z S.vac
      let U := R.pulse.apply.symm.trans F.radial
      ‖x.F.free (L*t) (F.radial u) -
        U (R.upper.fit.flat.bounded (fun p => forward c.hbar (L*t) p.1) (R.pulse.apply u))‖ ≤
        L^(-59/64 : ℝ) := by
  have hFree : x.F = S.fock c.hbar := by
    change x.θ.boundary.fock = _
    rw [hx]
    rfl
  have hGood : Canonical.GoodFamily e ((fun u : Label => [(u, (0 : ℝ))]) '' {z}) := by
    rw [image_singleton]
    exact he.singleton 0 (by simpa only [abs_zero] using he.horizon.1)
  have hEntry := newton_unplaced_launch hF w e A S B hx hp hl {z} isCompact_singleton hGood 1
  have hSpatial := newton_rest_spatial_cube R A S B hFree hz₀
  have hLow := newton_launch_separation hF ho w A S B hx hz
  obtain ⟨K, hK, r₀, _, hPhase⟩ := newton_rest_phase R
  have hGrow := tendsto_rpow_atTop (show 0 < (1/64 : ℝ) by norm_num)
  have hCutGrow := tendsto_rpow_atTop (show 0 < (1/2 : ℝ) by norm_num)
  filter_upwards [eventually_ge_atTop (1 : ℝ), hEntry, hSpatial, hLow,
    hGrow.eventually_ge_atTop (K * (τ+3)), hCutGrow.eventually_ge_atTop r₀]
    with L hL₁ hUnplaced hSpatial hLow hSmall hLarge t ht
  intro u U
  have hL : 0 < L := zero_lt_one.trans_le hL₁
  obtain ⟨k, hk, hkN⟩ := hSpatial
  let r := L^(1/2 : ℝ)
  let D := L^(-15/16 : ℝ)
  have hP := hPhase hLarge (L*t) (R.pulse.apply u) k hk
  have hU : U (R.pulse.apply u) = F.radial u := by
    rw [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.symm_apply_apply]
  have hu : ‖R.pulse.apply u‖ = 1 := by
    simp only [u, LinearIsometryEquiv.norm_map, S.vac_norm]
  have hClock : |L*t| / r^8 ≤ τ * D := by
    have hPower : r^8 = L^(4 : ℝ) := by
      dsimp only [r]
      rw [← Real.rpow_mul_natCast hL.le]
      norm_num
    have hTime : L / L^(4 : ℝ) = L^(-3 : ℝ) := by
      calc
        _ = L^(1 : ℝ) / L^(4 : ℝ) := by rw [Real.rpow_one]
        _ = _ := by rw [← Real.rpow_sub hL]; norm_num
    calc
      _ = |t| * L^(-3 : ℝ) := by
        rw [abs_mul, abs_of_pos hL, hPower, mul_comm L, mul_div_assoc, hTime]
      _ ≤ τ * L^(-3 : ℝ) := mul_le_mul_of_nonneg_right ht (Real.rpow_nonneg hL.le _)
      _ ≤ τ * D := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hL₁ (by norm_num)) ((abs_nonneg t).trans ht)
  have hInv : L⁻¹ ≤ D := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hL₁ (by norm_num)
  have hCut : ‖x.F.energy.P (Iic r) (F.radial u)‖ ≤ 2 * D := by
    have hPlace : ‖launch w z L - F.particle u‖ ≤ L⁻¹ := by
      change ‖launch w z L - newtonUnplaced F A S B L z S.vac‖ ≤ L⁻¹
      simpa only [pow_one] using hUnplaced z rfl
    rw [two_mul]
    exact (radial_low_norm hF r (launch w z L) u).trans
      (add_le_add hLow (hPlace.trans hInv))
  have hSpatialSmall : ‖k‖ / r^3 ≤ D := by
    have hPower : r^3 = L^(3/2 : ℝ) := by
      dsimp only [r]
      rw [← Real.rpow_mul_natCast hL.le]
      norm_num
    calc
      _ ≤ L^(1/16 : ℝ) / r^3 := div_le_div_of_nonneg_right hkN (by dsimp only [r]; positivity)
      _ = L^(-23/16 : ℝ) := by rw [hPower, ← Real.rpow_sub hL]; norm_num
      _ ≤ D := Real.rpow_le_rpow_of_exponent_le hL₁ (by norm_num)
  dsimp only at hP
  rw [hU, hu, mul_one] at hP
  apply hP.trans
  calc
    _ ≤ K * (τ * D + 2 * D + D) :=
      mul_le_mul_of_nonneg_left (add_le_add (add_le_add hClock hCut) hSpatialSmall) hK
    _ = (K * (τ+3)) * D := by ring
    _ ≤ L^(1/64 : ℝ) * D := mul_le_mul_of_nonneg_right hSmall (Real.rpow_nonneg hL.le _)
    _ = _ := by rw [← Real.rpow_add hL]; norm_num

end QG.Scalar.Fields
