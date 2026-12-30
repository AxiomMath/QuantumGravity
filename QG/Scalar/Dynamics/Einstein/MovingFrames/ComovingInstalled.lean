import QG.Scalar.Dynamics.Einstein.MovingFrames.ComovingWait
import QG.Scalar.Dynamics.Einstein.MovingFrames.ComovingRotation
import QG.Scalar.Dynamics.Einstein.Rotations.TinyPlacement

/-! Both identifications of the installed experiment, in the normalized
comoving graphs. A laboratory energy floor suffices for the five late
maps. The two physical colour flows have their own full graph bounds. -/

noncomputable section

namespace QG.Scalar.Fields
open ScalarModel Boson Recognition Scattering QG.Scalar.Dynamics.Radiation

set_option autoImplicit false
set_option maxHeartbeats 1300000

variable {c : Constants} {x : Realized c} {f : Factors x}

private theorem comoving_placement (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (hBounds : Canonical.FactorBounds f) {j : ℝ} (hj : 0 < j) (hLow : NewtonLowSquare f S j) :
    ComovingPrice x (newtonPlacement f) ∧ ComovingPrice x (newtonPlacement f).symm := by
  let r := (j/2)/c.length^2
  have hLen : 0 < c.length := Real.sqrt_pos.mpr (mul_pos c.gravity c.quantum)
  have hr : 0 < r := div_pos (half_pos hj) (pow_pos hLen _)
  let d := c.hbar * Real.sqrt r / 2
  have hRoot : 0 < c.hbar * Real.sqrt r := mul_pos c.quantum (Real.sqrt_pos.mpr hr)
  have hd : 0 < d := half_pos hRoot
  have hGap : (d/c.hbar)^2 < r := by
    have hlt : d/c.hbar < Real.sqrt r := (div_lt_iff₀ c.quantum).mpr
      ((half_lt_self hRoot).trans_eq (mul_comm _ _))
    exact (pow_lt_pow_left₀ hlt (div_nonneg hd.le c.quantum.le) (by decide : (2 : ℕ) ≠ 0)).trans_eq
      (Real.sq_sqrt hr.le)
  refine comovingPrice_fixed S hF (newtonPlacement f) hd
    (fun v hv => (response_weak_placement_low_identity hF _ hGap hLow hv).1) ?_
  obtain ⟨a, a'⟩ := hBounds f.emission (by simp)
  obtain ⟨b, b'⟩ := hBounds f.occupied (by simp)
  obtain ⟨d, d'⟩ := hBounds f.clockRotation (by simp)
  obtain ⟨g, g'⟩ := hBounds f.binding (by simp)
  obtain ⟨p, p'⟩ := hBounds f.placement (by simp)
  constructor
  · exact Canonical.graphControl_trans (Canonical.graphControl_trans
      (Canonical.graphControl_trans (Canonical.graphControl_trans a b) d') g) p
  · simp only [newtonPlacement, LinearIsometryEquiv.symm_trans, LinearIsometryEquiv.symm_symm]
    exact Canonical.graphControl_trans p' (Canonical.graphControl_trans g'
      (Canonical.graphControl_trans d (Canonical.graphControl_trans b' a')))

/-- At zero amplitude the placement has a strict fixed low-energy
interval. Apply the radial price in both orientations of every wait,
and the particle price only at physical entrance. -/
theorem comoving_installed_both (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (hAssigned : Assigned x f) (hBounds : Canonical.FactorBounds f)
    {j : ℝ} (hj : 0 < j) (hLow : NewtonLowSquare f S j)
    (hParticle : ∀ v, boundedEnergy x 1 v → f.particle v = v)
    (hRegular : ComovingPrice x f.regular ∧ ComovingPrice x f.regular.symm)
    {d : ℝ} (hd : 0 < d)
    (hRadial : ClosingListHomogeneous (x := x) f.radial d)
    (hReverse : ClosingListHomogeneous (x := x) f.radial.symm d) :
    ComovingPrice x x.J ∧ ComovingPrice x x.J.symm ∧ ComovingWaits x := by
  obtain ⟨hP, hP'⟩ := comoving_placement S hF hBounds hj hLow
  obtain ⟨hA,hA'⟩ := comovingPrice_fixed S hF f.particle one_pos hParticle (hBounds _ (by simp))
  obtain ⟨h₁, h₂⟩ := hBounds f.radial (by simp)
  have hV := comovingPrice_of_homogeneous S hF f.radial hd hRadial h₁
  have hV' := comovingPrice_of_homogeneous S hF f.radial.symm hd hReverse h₂
  let U := (newtonPlacement f).trans f.regular
  have hU := hP.trans hRegular.1
  have hU' : ComovingPrice x U.symm := by
    dsimp only [U]
    rw [LinearIsometryEquiv.symm_trans]
    exact hRegular.2.trans hP'
  have hJ : x.J = U.trans f.particle := hAssigned.2.1
  have hUV : x.J.trans x.energyMap = U.trans f.radial := by
    ext v
    simp only [hJ, hAssigned.1, LinearIsometryEquiv.trans_apply,
      LinearIsometryEquiv.symm_apply_apply]
  refine ⟨?_,?_,?_⟩
  · rw [hJ]
    exact hU.trans hA
  · rw [hJ, LinearIsometryEquiv.symm_trans]
    exact hA'.trans hU'
  · apply comoving_waits S hF
    · rw [hUV]
      exact hU.trans hV
    · rw [hUV, LinearIsometryEquiv.symm_trans]
      exact hV'.trans hU'

theorem comoving_installed (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (hAssigned : Assigned x f) (hBounds : Canonical.FactorBounds f)
    {j : ℝ} (hj : 0 < j) (hLow : NewtonLowSquare f S j)
    (hParticle : ∀ v, boundedEnergy x 1 v → f.particle v = v)
    (hRegular : ComovingPrice x f.regular ∧ ComovingPrice x f.regular.symm)
    {d : ℝ} (hd : 0 < d)
    (hRadial : ClosingListHomogeneous (x := x) f.radial d)
    (hReverse : ClosingListHomogeneous (x := x) f.radial.symm d) :
    ComovingPrice x x.J.symm ∧ ComovingWaits x :=
  (comoving_installed_both S hF hAssigned hBounds hj hLow hParticle hRegular hd hRadial hReverse).2

end QG.Scalar.Fields
