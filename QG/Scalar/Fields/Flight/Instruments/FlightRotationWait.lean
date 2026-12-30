import QG.Scalar.Scattering.Products.MarkTransport
import QG.Scalar.Fields.Returns.Closing.RareReturnWord

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel Boson Scattering

open private energyMap_wait from QG.Scalar.Fields.Returns.Closing.RareReturnWord

set_option autoImplicit false

/-- In the assigned field coordinates the physical wait commutes with
every rest-preserving Lorentz transformation. -/
theorem flight_rotation_wait {c : Constants} {x : Realized c}
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar) {f : Factors x} (hf : Assigned x f)
    (R : Lorentz) (hR : R.L (1,0) = (1,0)) (t : ℝ) (v : x.H.E) :
    S.boost R (x.J.symm (x.wait t (x.J v))) = x.J.symm (x.wait t (x.J (S.boost R v))) := by
  let P := x.J.trans x.energyMap
  have hP (w : x.H.E) : S.boost R (P w) = P (S.boost R w) := by
    have hm := spectralProduct_motion hf (RadialMotion.rotate R hR) w
    change x.F.boost R (P w) = P (x.F.boost R w) at hm
    rwa [hF] at hm
  have hWait (w : x.H.E) :
      P (x.J.symm (x.wait t (x.J w))) = (S.fock c.hbar).free t (P w) := by
    change x.energyMap (x.J (x.J.symm (x.wait t (x.J w)))) =
      (S.fock c.hbar).free t (x.energyMap (x.J w))
    rw [x.J.apply_symm_apply, energyMap_wait, hF]
  have hFree (w : x.H.E) : S.boost R ((S.fock c.hbar).free t w) =
      (S.fock c.hbar).free t (S.boost R w) := by
    let T := freeOrbit (S.fock c.hbar) c.quantum
    have ht : ((-t, 0) : Four) = (-t) • ((1, 0) : Four) := by simp
    have hFix : R.L (-t, 0) = (-t, 0) := by rw [ht, map_smul, hR]
    rw [← T.time t w, ← T.time t (S.boost R w)]
    exact (S.boost_translates c.quantum R (-t, 0) w).trans (by rw [hFix])
  apply P.injective
  rw [← hP, hWait, hWait, hFree, hP]

end QG.Scalar.Fields
