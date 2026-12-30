import QG.Scalar.Scattering.LateTime.Angles.LateAxisSpin
import QG.Scalar.Scattering.LateTime.Angles.LateBlockBoost
import QG.Scalar.Scattering.AnnularFrames.CellAnnularTripleOrientation
import QG.Scalar.Scattering.LateTime.Groups.LogMassReconstruct
import QG.Scalar.Scattering.SoftLimits.Packets.SoftRecoil

/-! The rotation of a conserving quartic pair is a pullback in both spin slots. -/

noncomputable section

open scoped BigOperators ComplexConjugate

namespace QG.Scalar.Scattering

open ScalarModel QG.Scalar.Binding Boson Canonical.LogMass Canonical.ActiveBands

open private rotationInv from QG.Scalar.BlackHoles.Binding.Vacancies.VacancyOrbit
open private spatialRotationLorentz
  from QG.Scalar.Scattering.AnnularFrames.CellAnnularTripleOrientation
open private screenTransport_lorentz_smul from QG.Scalar.Scattering.LateTime.Groups.LogMassReconstruct
open private timelike_pair_leg_ne_zero from QG.Scalar.Scattering.SoftLimits.Packets.SoftRecoil

private theorem lateAxisKernel_spin (R : VacancyRotation) {M : ℝ} (hM : 0 < M)
    (p : Shell 2) (i a : Spins 2) :
    boostSpin (spatialRotationLorentz (rotationInv R)) (M • (R.val ∘ p)) i a =
      lateAxisSpin R p i a := by
  let L := spatialRotationLorentz (rotationInv R)
  have h (z : Space3) (u v : Component) :
      componentTransport L.L (M • z) u v = componentTransport L.L z u v := by
    rcases u with ⟨u₁,u₂⟩ | u <;> rcases v with ⟨v₁,v₂⟩ | v <;>
      simp only [componentTransport, screenTransport_lorentz_smul L hM]
  change (∏ l, componentTransport L.L (M • R.val (p l)) (i l) (a l)) = _
  simp_rw [h]
  rfl

/-- At a common positive mass and away from the pair poles, the rotation of
the momenta acts on the active quartic band by inverse spin transport. -/
theorem late_axis_kernel (d : Canonical.ActiveBands.Data) (A : CollisionData)
    (c : Constants) (k : ℕ) (R : VacancyRotation) {M : ℝ} (hM : 0 < M)
    {p q : Shell 2} (hp : total p = (1, 0)) (hq : total q = (1, 0))
    (ho : Canonical.ActiveBands.OffPairPoles 2 2 p q) (i j : Spins 2) :
    let K := Canonical.ActiveBands.block d A c k 2 2
    K (M • (R.val ∘ p)) (M • (R.val ∘ q)) i j =
      ∑ a, ∑ b, lateAxisSpin R q j b * K (M • p) (M • q) a b * lateAxisSpin R p i a := by
  let F := spatialRotationLorentz R
  let L := spatialRotationLorentz (rotationInv R)
  let P (r : Shell 2) := M • (R.val ∘ r)
  have hForward (r : Shell 2) : momentumMap F ∘ (M • r) = P r := by
    funext l
    change R.val (M • r l) = M • R.val (r l)
    exact map_smul R.val M (r l)
  have hInverse (r : Shell 2) : momentumMap L ∘ P r = M • r := by
    funext l
    change R.val.symm (M • R.val (r l)) = M • r l
    rw [map_smul, LinearIsometryEquiv.symm_apply_apply]
  have hTotal (r : Shell 2) (hr : total r = (1, 0)) : total (P r) = (M, 0) := by
    rw [← hForward, ordinary_total_momentumMap, total_smul M hM.le, hr]
    change (M * 1, R.val (M • (0 : Space3))) = (M, 0)
    simp
  have hMassShell (r : Shell 2) (hr : total r = (1, 0)) : massShell (P r) := by
    have hFuture : total (P r) ∈ futureCone := by
      rw [hTotal r hr]
      simpa [futureCone] using hM
    exact ⟨timelike_pair_leg_ne_zero _ hFuture, invariantMass_pos_of_future _ hFuture⟩
  have hpFuture : total p ∈ futureCone := by rw [hp]; exact unitOccupationTotal_future
  have hRegular : OffPairPoles 2 2 (P p) (P q) := by
    intro a b
    unfold pairDistance
    rw [← hForward, ← hForward,
      pairCos_momentumMap_smul F hM p q hpFuture (hp.trans hq.symm)]
    exact ho a b
  have h := late_block_boost d A c k L (P p) (P q) le_rfl le_rfl
    (hMassShell p hp) (hMassShell q hq) ((hTotal p hp).trans (hTotal q hq).symm) hRegular i j
  simp only [boostSpin_conj, hInverse] at h
  simpa only [P, L, lateAxisKernel_spin R hM] using h

end QG.Scalar.Scattering
