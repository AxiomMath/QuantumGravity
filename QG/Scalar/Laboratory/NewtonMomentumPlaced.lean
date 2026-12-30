import QG.Scalar.Laboratory.NewtonBareEntry
import QG.Scalar.Laboratory.NewtonMomentumTrial
import QG.Scalar.Laboratory.NewtonPlacementPower

/-! The high power on a protected load uses only the two maps after placement. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Laboratory

open ScalarModel Boson Fields Recognition QG.Spectral

set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {c : Constants} {x : Realized c} {F : Factors x}
    {pack : Packets x} {collision : CollisionData}

/-- The five-map placement is rapidly close to the identity in norm.
Use its coarse graph control at one higher order on that difference.
The only same-order high graph in this argument is on regular then radial. -/
theorem NewtonMomentumTrial.value_placed {R : Canonical.RadialProduct.Data pack collision F}
    {A : Shear c} {S : Sectors x.H} {B : WhiteBasis} (trial : NewtonMomentumTrial R A S B)
    (hf : Assigned x F) (w : Field x) (e : Canonical.Background x)
    (hx : x.θ.boundary = A.boundary S B)
    {J₀ : ℝ} (hp : Canonical.BH.protectedCentres w e J₀) (hl : NewtonLowSquare F S J₀)
    (placed : GraphControl x.F.energy (newtonPlacement F))
    (after : QG.Scalar.Integration.PowerOrderOn x.F.energy (F.regular.trans F.radial) univ 16 16) :
    MomentumValue w S := by
  have hFree : x.F = S.fock c.hbar := by
    change x.θ.boundary.fock = _
    rw [hx]
    rfl
  apply trial.value_of_power hf w e hx hp hl
  intro z hComm hGood v hOrders
  let u (L : ℝ) := S.scaling L (S.displacement (L • amplitude c.hbar z) (v L))
  have hBare (m : ℕ) : ∃ C ≥ (0 : ℝ), ∀ᶠ L : ℝ in atTop,
      x.F.energy.graphBound m (u L) (C * L^m) := by
    obtain ⟨C, hC, bound⟩ := newton_bare_scaled_power c S z m
    refine ⟨C, hC, ?_⟩
    filter_upwards [hOrders m, eventually_ge_atTop (1 : ℝ)] with L hOrder hL
    obtain ⟨r, hr, hrN⟩ := hOrder
    obtain ⟨s, hs, hsN⟩ := bound hL (v L) r hr
    rw [hFree]
    exact ⟨s, hs, hsN.trans (mul_le_of_le_one_right (by positivity) hrN)⟩
  have hRapid (m : ℕ) : ∀ᶠ L : ℝ in atTop,
      ‖newtonPlacement F (u L) - u L‖ ≤ (L^m)⁻¹ := by
    have face := newton_unplaced_error hf w e A S B hx hp hl {z} isCompact_singleton hGood m
    filter_upwards [face, hOrders (2*(m+1)), eventually_gt_atTop (0 : ℝ)] with L hFace hv hL
    obtain ⟨y, hy, hyN⟩ := hv
    have h := hFace z rfl (v L) y hy
    have hEntry : newtonUnplaced F A S B L z (v L) = (F.regular.trans F.particle) (u L) := by
      change F.particle (newtonParticleEntry F A S B L z (v L)) = _
      rw [newton_bare_entry F A S B hComm hL]
      rfl
    rw [newton_momentum_power_entry w S A B hx z hComm hL, hEntry] at h
    rw [← newton_placement_difference hf]
    exact h.trans (mul_le_of_le_one_right (by positivity) hyN)
  obtain ⟨C, hC, bound⟩ := newton_placement_power (freeOrbit x.F c.quantum).positive
    placed u hBare hRapid
  obtain ⟨K, hK, carry⟩ := after
  refine ⟨K*C, mul_nonneg hK hC, ?_⟩
  filter_upwards [bound, eventually_gt_atTop (0 : ℝ)] with L hBound hL
  rw [newton_momentum_power_entry w S A B hx z hComm hL]
  apply (transportBound (sharpReturn_energy_transport x) _ _ _).mpr
  have eq : x.energyMap (x.J (u L)) =
      (F.regular.trans F.radial) (newtonPlacement F (u L)) := by
    rw [hf.1, hf.2.1]
    change F.radial (F.particle.symm (F.particle (F.regular (newtonPlacement F (u L))))) = _
    rw [F.particle.symm_apply_apply]
    rfl
  change x.F.energy.graphBound 16 (x.energyMap (x.J (u L))) _
  rw [eq, mul_assoc]
  obtain ⟨s, hs, hsN⟩ := hBound
  obtain ⟨t, ht, htN⟩ := carry _ (mem_univ _) s hs
  exact ⟨t, ht, htN.trans (mul_le_mul_of_nonneg_left hsN hK)⟩

end QG.Scalar.Laboratory
