import QG.Scalar.Measurements.NullFaces.Flux.SeedPolarLocal
import QG.Scalar.Measurements.NullFaces.Charts.SeedPolarMargins

/-! The marked affine endpoint of a high-mode residual orbit. -/

noncomputable section

open Filter Matrix Set QG.ScalarModel
open QG.ScalarModel.Null (Duo Harmonics ModeIndex angular polarA)
open QG.Canonical.Null (Diamond polarB polarJ polarM polarProfile rawEven)
open scoped Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open private seedPolarMomentum_unique from QG.Scalar.Measurements.NullFaces.Flux.SeedPolarLocal

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {b : ℝ}

/-- The determinant margin and normalized momentum equation turn the
local residual orbit on the original rim into zero affine readback. -/
theorem seedPolarRim_profile_of_orbit (D : Diamond e b z) (H : Harmonics) (j : ModeIndex)
    (v : Source) (hD : FacePolarCertified D) (hj : 2 ≤ j.degree) (hr : 0 < D.rim)
    {F : ℝ → ℝ} (hF : polarProfile D H v j F)
    {N : ℝ → Duo} (hN0 : N 0 = 0) (hN : ContinuousWithinAt N (Ici 0) 0)
    (hNd : ∀ r ∈ Ioc 0 D.rim, HasDerivAt N
      ((2 : ℝ) • (polarB D (angular j) r).transpose.mulVec (deriv (rawEven D H v j) r) -
        (polarJ D r).transpose.mulVec (N r)) r)
    (hOrbit : ∃ q : Duo, rawEven D H v j D.rim = (polarB D (angular j) D.rim).mulVec q ∧
      N D.rim = (polarM D (angular j) D.rim).mulVec q) :
    F D.B = 0 := by
  obtain ⟨M,hM0,hM,hMd⟩ := hF
  let r := D.rim
  let a := angular j
  let G := polarM D a r
  have hr' : r ∈ Ioc 0 D.rim := ⟨hr,le_rfl⟩
  have hEq := seedPolarMomentum_unique (Y := rawEven D H v j) (hM0.trans hN0.symm)
    hM hN (fun s hs => (hMd s hs).1) hNd hr'
  have hdeg : (2 : ℝ) ≤ j.degree := by exact_mod_cast hj
  have ha : 2 < a := by
    dsimp [a,angular]
    nlinarith [mul_nonneg (sub_nonneg.mpr hdeg) (show 0 ≤ (j.degree : ℝ)+3 by positivity)]
  have hA : 0 < polarA c a :=
    Real.sqrt_pos.2 (div_pos (mul_pos (by linarith) (sub_pos.mpr ha)) (QG.Geometry.gamma_pos c))
  have hdet : IsUnit G.det := isUnit_iff_ne_zero.mpr ((show 0 < (polarA c a)^4*r^2/4 by positivity).trans_le
    (hD.det hr' j hj).1).ne'
  obtain ⟨q,hY,hq⟩ := hOrbit
  have hInv : G⁻¹.mulVec (G.mulVec q) = q := by
    rw [mulVec_mulVec, nonsing_inv_mul _ hdet,one_mulVec]
  have hRead := (hMd r hr').2
  change F (D.affine r) = (rawEven D H v j r -
    (polarB D a r).mulVec (G⁻¹.mulVec (M r))) (if j.type = .polar then 0 else 1) /
      Real.sqrt c.hbar at hRead
  change M r = N r at hEq
  change rawEven D H v j r = (polarB D a r).mulVec q at hY
  change N r = G.mulVec q at hq
  rw [show D.affine r = D.B from D.ends.2.1,hEq,hq,hInv,hY,sub_self] at hRead
  simpa using hRead

end QG.Scalar.Laboratory
