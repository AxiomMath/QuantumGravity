import QG.Scalar.Scattering.AnnularFrames.CellAnnularVelocityCarrier
import QG.Scalar.Scattering.AnnularFrames.CellAnnularSpectral
import QG.Scalar.Scattering.Reserves.ReserveHalfRotation
import QG.Scalar.Scattering.Reserves.ReserveHalfSign
import QG.Scalar.Scattering.Reserves.ReserveMate

/-! Rotationless boosts and the induced rest action on the common packet chart. -/

noncomputable section
open MeasureTheory Filter Function
open scoped InnerProductSpace ComplexConjugate

namespace QG.Scalar.Scattering.AnnularFrame
open ScalarModel Boson Canonical.CellFrame Canonical.LogMass
open QG.Scalar.Binding.RowSign (weight)

open private velocityFour_future velocityFour_square
  from QG.Scalar.Scattering.AnnularFrames.CellAnnularVelocityCoordinates
open private momentumAt_velocity from QG.Scalar.Scattering.AnnularFrames.CellAnnularVelocityDisintegration
open private boostTo_scale_total from QG.Scalar.Scattering.PhaseSpace.PairFibreLorentz
open private reserve_transport_compose from QG.Scalar.Scattering.Reserves.ReserveHalfRotation
open private transport_weight from QG.Scalar.Scattering.Reserves.ReserveHalfSign
open private reverseFour reserve_boost_reverse reserve_component_reverse
  from QG.Scalar.Scattering.Reserves.ReserveMate

/-- The rotationless boost taking the unit-rest four-vector to velocity `u`. -/
def rotationlessBoost (u : Space3) : Lorentz :=
  pairBoost (velocityFour u) (velocityFour_future u)

theorem invariantMass_velocityFour (u : Space3) : invariantMass (velocityFour u) = 1 := by
  unfold invariantMass
  rw [velocityFour_square]
  norm_num

theorem rotationlessBoost_unit (u : Space3) :
    (rotationlessBoost u).L (1, 0) = velocityFour u := by
  change boostTo (velocityFour u) (1, 0) = velocityFour u
  simpa only [invariantMass_velocityFour] using
    boostTo_mass_rest (velocityFour u) (velocityFour_future u)

/-- The residual Lorentz action after both total momenta have been brought to rest. -/
def velocityRestRotation (A : Lorentz) (u : Space3) : Lorentz :=
  composeBoost (inverseBoost (rotationlessBoost (velocityAction A u)))
    (composeBoost A (rotationlessBoost u))

theorem velocityRestRotation_unit (A : Lorentz) (u : Space3) :
    (velocityRestRotation A u).L (1, 0) = (1, 0) := by
  change (rotationlessBoost (velocityAction A u)).L.symm
    (A.L ((rotationlessBoost u).L (1, 0))) = (1, 0)
  rw [rotationlessBoost_unit, ← velocityFour_action, ← rotationlessBoost_unit (velocityAction A u),
    LinearEquiv.symm_apply_apply]

theorem compose_rotationlessBoost_velocityRestRotation (A : Lorentz) (u : Space3) :
    composeBoost (rotationlessBoost (velocityAction A u)) (velocityRestRotation A u) =
      composeBoost A (rotationlessBoost u) := by
  have extL {B C : Lorentz} (h : B.L = C.L) : B = C := by
    cases B
    cases C
    cases h
    rfl
  apply extL
  ext p : 1
  let B := rotationlessBoost (velocityAction A u)
  change B.L (B.L.symm (A.L ((rotationlessBoost u).L p))) = A.L ((rotationlessBoost u).L p)
  exact B.L.apply_symm_apply _

theorem momentumMap_smul_positive (A : Lorentz) {m : ℝ} (hm : 0 < m) (k : Space3) :
    momentumMap A (m • k) = m • momentumMap A k := by
  have hnull : nullVec (m • k) = m • nullVec k :=
    Prod.ext (by simp [nullVec, norm_smul, Real.norm_of_nonneg hm.le]) rfl
  unfold momentumMap
  rw [hnull, A.L.map_smul]
  rfl

theorem occupationVelocityShell_eq_momentumMap (ϑ : Cutoff) {n : ℕ}
    (z : OccupationVelocitySpace n) :
    occupationVelocityShell ϑ z = momentumMap (rotationlessBoost z.2.1) ∘
      (massAt ϑ z.1 • z.2.2) := by
  rw [occupationVelocityShell_formula]
  funext i
  have hm := massAt_pos ϑ z.1
  have hnull : nullVec (massAt ϑ z.1 • z.2.2 i) = massAt ϑ z.1 • nullVec (z.2.2 i) :=
    Prod.ext (by simp [nullVec, norm_smul, Real.norm_of_nonneg hm.le]) rfl
  change (boostTo (massAt ϑ z.1 • velocityFour z.2.1)
      (massAt ϑ z.1 • nullVec (z.2.2 i))).2 =
    (boostTo (velocityFour z.2.1) (nullVec (massAt ϑ z.1 • z.2.2 i))).2
  rw [hnull, boostTo_scale_total hm _ (velocityFour_future z.2.1)]

/-- Lorentz transformation in the product chart preserves log mass and acts
by the induced rotation on the unit-rest shell. -/
def occupationVelocityAction (A : Lorentz) {n : ℕ} (z : OccupationVelocitySpace n) :
    OccupationVelocitySpace n :=
  (z.1, (velocityAction A z.2.1, momentumMap (velocityRestRotation A z.2.1) ∘ z.2.2))

theorem occupationVelocityShell_action (ϑ : Cutoff) (A : Lorentz) {n : ℕ}
    (z : OccupationVelocitySpace n) :
    occupationVelocityShell ϑ (occupationVelocityAction A z) =
      momentumMap A ∘ occupationVelocityShell ϑ z := by
  rw [occupationVelocityShell_eq_momentumMap, occupationVelocityShell_eq_momentumMap]
  funext i
  let B := rotationlessBoost z.2.1
  let B' := rotationlessBoost (velocityAction A z.2.1)
  let R := velocityRestRotation A z.2.1
  let m := massAt ϑ z.1
  change momentumMap B' (m • momentumMap R (z.2.2 i)) =
    momentumMap A (momentumMap B (m • z.2.2 i))
  rw [← momentumMap_smul_positive R (massAt_pos ϑ z.1), ← momentum_compose,
    compose_rotationlessBoost_velocityRestRotation, momentum_compose]

theorem invariantMass_mass_velocity (ϑ : Cutoff) (y : ℝ) (u : Space3) :
    invariantMass (massAt ϑ y • velocityFour u) = massAt ϑ y := by
  rw [← momentumAt_velocity]
  exact invariantMass_momentumAt ϑ _ _

/-- Charge on invariant Cartesian momenta becomes multiplication by the
indicator of the four-vector specified by the first two coordinates. -/
theorem occupationVelocityShell_freeTotal (c : Constants) (ϑ : Cutoff) {n : ℕ}
    (z : OccupationVelocitySpace n) (hq : total z.2.2 = (1, 0)) :
    freeTotal c.hbar (c.hbar⁻¹ • occupationVelocityShell ϑ z) =
      massAt ϑ z.1 • velocityFour z.2.1 := by
  rw [freeTotal_eq_total, smul_inv_smul₀ c.quantum.ne']
  exact occupationVelocityShell_total ϑ z hq

theorem ae_occupationVelocityShell_charge (c : Constants) (ϑ : Cutoff) (n : ℕ) :
    ∀ᵐ z ∂occupationVelocityProduct ϑ n,
      freeTotal c.hbar (c.hbar⁻¹ • occupationVelocityShell ϑ z) =
        massAt ϑ z.1 • velocityFour z.2.1 :=
  (ae_occupationVelocityProduct_restTotal ϑ n).mono (occupationVelocityShell_freeTotal c ϑ)

theorem ae_occupationVelocityShell_massEvent (c : Constants) (ϑ : Cutoff) (n : ℕ)
    (massFloor : ℝ) :
    ∀ᵐ z ∂occupationVelocityProduct ϑ n,
      freeTotal c.hbar (c.hbar⁻¹ • occupationVelocityShell ϑ z) ∈
        massEvent (c := c) massFloor ↔ massFloor ≤ massAt ϑ z.1 / c.mass := by
  filter_upwards [ae_occupationVelocityShell_charge c ϑ n] with z hz
  change massFloor ≤ invariantMass (freeTotal c.hbar _) / c.mass ↔ _
  rw [hz, invariantMass_mass_velocity]

/-- The two ways to transport a rest-screen spin coefficient to the outgoing
lab frame agree leg by leg, including on scalar components. -/
theorem occupationVelocity_transport_action (ϑ : Cutoff) (A : Lorentz) {n : ℕ}
    (z : OccupationVelocitySpace n) (hq : ∀ i, z.2.2 i ≠ 0) (f : Spins (2+n) → ℂ) :
    transport A.L (occupationVelocityShell ϑ z)
        (transport (rotationlessBoost z.2.1).L z.2.2 f) =
      transport (rotationlessBoost (velocityAction A z.2.1)).L
        (momentumMap (velocityRestRotation A z.2.1) ∘ z.2.2)
        (transport (velocityRestRotation A z.2.1).L z.2.2 f) := by
  let B := rotationlessBoost z.2.1
  let B' := rotationlessBoost (velocityAction A z.2.1)
  let R := velocityRestRotation A z.2.1
  let m := massAt ϑ z.1
  have hm : 0 < m := massAt_pos ϑ z.1
  have hscaled : ∀ i, (m • z.2.2) i ≠ 0 :=
    fun i => smul_ne_zero hm.ne' (hq i)
  have hmomentum : momentumMap R ∘ (m • z.2.2) = m • (momentumMap R ∘ z.2.2) :=
    funext fun i => momentumMap_smul_positive R hm (z.2.2 i)
  change transport A.L (occupationVelocityShell ϑ z) (transport B.L z.2.2 f) =
    transport B'.L (momentumMap R ∘ z.2.2) (transport R.L z.2.2 f)
  rw [occupationVelocityShell_eq_momentumMap, ← transport_lorentz_smul_momenta B hm]
  change transport A.L (fun i => momentumMap B ((m • z.2.2) i))
      (transport B.L (m • z.2.2) f) = _
  rw [reserve_transport_compose A B hscaled]
  have he : composeBoost A B = composeBoost B' R :=
    (compose_rotationlessBoost_velocityRestRotation A z.2.1).symm
  rw [he, ← reserve_transport_compose B' R hscaled]
  change transport B'.L (momentumMap R ∘ (m • z.2.2)) _ = _
  rw [hmomentum,
    transport_lorentz_smul_momenta R hm, transport_lorentz_smul_momenta B' hm]

/-- Reverse the lab total velocity and the unit-rest spatial momenta. -/
def occupationVelocityReverse {n : ℕ} (z : OccupationVelocitySpace n) :
    OccupationVelocitySpace n :=
  (z.1, (-z.2.1, -z.2.2))

private theorem velocityFour_neg (u : Space3) : velocityFour (-u) = reverseFour (velocityFour u) := by
  simp [velocityFour, reverseFour]

theorem occupationVelocityShell_reverse (ϑ : Cutoff) {n : ℕ}
    (z : OccupationVelocitySpace n) :
    occupationVelocityShell ϑ (occupationVelocityReverse z) = -occupationVelocityShell ϑ z := by
  rw [occupationVelocityShell_eq_momentumMap, occupationVelocityShell_eq_momentumMap]
  funext i
  change (boostTo (velocityFour (-z.2.1)) (nullVec (massAt ϑ z.1 • -z.2.2 i))).2 = _
  rw [velocityFour_neg, smul_neg, show ∀ k : Space3, nullVec (-k) = reverseFour (nullVec k) from
    fun k => by simp [nullVec, reverseFour], reserve_boost_reverse]
  rfl

theorem occupationVelocity_transport_reverse {n : ℕ} (u : Space3) (q : Shell n)
    (f : Spins n → ℂ) (i : Spins n) :
    conj (transport (rotationlessBoost u).L q f i) =
      transport (rotationlessBoost (-u)).L (-q) (fun r => conj (f r)) i := by
  simp only [rotationlessBoost, velocityFour_neg, transport, map_sum, map_mul, map_prod]
  apply Finset.sum_congr rfl
  intro r _
  congr 1
  exact Finset.prod_congr rfl fun l _ =>
    (reserve_component_reverse _ _ _ _).symm

theorem occupationVelocity_transport_sign {n : ℕ} (u : Space3) (q : Shell n)
    (f : Spins n → ℂ) (i : Spins n) :
    weight i * transport (rotationlessBoost u).L q f i =
      transport (rotationlessBoost u).L q (fun r => weight r * f r) i :=
  transport_weight _ q f i

end QG.Scalar.Scattering.AnnularFrame
