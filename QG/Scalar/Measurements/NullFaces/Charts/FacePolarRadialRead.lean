import QG.Scalar.Measurements.NullFaces.Charts.FacePolarBackSubstitution
import QG.Scalar.Measurements.NullFaces.Charts.SeedPolarMomentumDerivative

/-! Exact radial back-substitution into the canonical high polar read. -/

noncomputable section

open Set Matrix QG.Canonical.Null
open QG.ScalarModel (Constants Realized Label Test)
open QG.ScalarModel.Null (Block2 Completion Duo ModeIndex Param Seed angular)
open scoped ContDiff Matrix Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

private theorem polarHasDerivAt_mulVec {A : ℝ → Block2} {v : ℝ → Duo}
    {r : ℝ} {A' : Block2} {v' : Duo}
    (hA : HasDerivAt A A' r) (hv : HasDerivAt v v' r) :
    HasDerivAt (fun s => (A s).mulVec (v s))
      (A'.mulVec (v r) + (A r).mulVec v') r := by
  apply hasDerivAt_pi.mpr
  intro i
  have hEntries := hasDerivAt_pi.mp (hasDerivAt_pi.mp hA i)
  have h := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin 2)))
    (fun j _ => (hEntries j).fun_mul (hasDerivAt_pi.mp hv j))
  simpa only [Matrix.mulVec, dotProduct, Pi.add_apply, Finset.sum_add_distrib] using h

/-- The radial reconstruction gives the original momentum equation and
exact read at every cut where the two polar matrix identities hold. -/
theorem facePolar_radial_read_at {M B : ℝ → Block2} {T t : ℝ → Duo}
    {r : ℝ} {J B' : Block2} {T' : Duo} (hInv : IsUnit (M r).det)
    (hMP : M r * facePolarP (M r) (B r) =
      2 • ((B r)ᵀ * facePolarO (M r) (B r)))
    (hM : HasDerivAt M
      ((2 : ℝ) • ((B r)ᵀ * (B' + B r * J)) - Jᵀ * M r - M r * J) r)
    (hB : HasDerivAt B B' r) (hT : HasDerivAt T T' r)
    (ht : HasDerivAt t (J.mulVec (t r) + (facePolarP (M r) (B r)).mulVec T') r) :
    let H s := T s + (B s).mulVec (t s)
    let N s := (M s).mulVec (t s)
    HasDerivAt N ((2 : ℝ) • (B r)ᵀ.mulVec (deriv H r) - Jᵀ.mulVec (N r)) r ∧
      H r - (B r).mulVec ((M r)⁻¹.mulVec (N r)) = T r := by
  intro H N
  let P := facePolarP (M r) (B r)
  let O := facePolarO (M r) (B r)
  let B₁ := B' + B r * J
  have hH : HasDerivAt H (O.mulVec T' + B₁.mulVec (t r)) r := by
    refine (hT.add (polarHasDerivAt_mulVec hB ht)).congr_deriv ?_
    simp only [O, facePolarO, ← show P = facePolarP (M r) (B r) from rfl, B₁,
      add_mulVec, one_mulVec, mulVec_add, ← mulVec_mulVec]
    abel
  have hMP' : M r * P = (2 : ℝ) • ((B r)ᵀ * O) := by
    simpa only [P, O, two_nsmul, two_smul] using hMP
  refine ⟨?_,?_⟩
  · refine (polarHasDerivAt_mulVec hM ht).congr_deriv ?_
    rw [hH.deriv]
    change (((2 : ℝ) • ((B r)ᵀ * B₁) - Jᵀ * M r - M r * J).mulVec (t r) +
      (M r).mulVec (J.mulVec (t r) + P.mulVec T')) = _
    simp only [N, sub_mulVec, smul_mulVec, mulVec_add, mulVec_mulVec, hMP', smul_add]
    abel
  · change T r + (B r).mulVec (t r) - (B r).mulVec ((M r)⁻¹.mulVec ((M r).mulVec (t r))) = T r
    have hRecover : (M r)⁻¹.mulVec ((M r).mulVec (t r)) = t r := by
      rw [mulVec_mulVec, nonsing_inv_mul _ hInv, one_mulVec]
    rw [hRecover, add_sub_cancel_right]

/-- Back-substitution into the literal high polar momentum read on the
original strict seed. The orbit derivative is the triangular equation
from Volume III `sp:III:char-backpolar`. -/
theorem SeedDiamondRawInputs.realize_polar_radial_read_at
    {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
    {z : Label} {τ b C : ℝ} (D : SeedDiamondRawInputs e z τ b)
    {χ : Test} {θ : Param} (hχ : Completion χ) (hz : Seed c χ θ z)
    (hStrict : Strict (D.realize hχ hz) C true) (j : ModeIndex) (hj : 2 ≤ j.degree)
    {r : ℝ} (hr : r ∈ Ioc 0 (D.realize hχ hz).rim) {T t : ℝ → Duo} {T' : Duo}
    (hT : HasDerivAt T T' r) :
    let A := D.realize hχ hz
    let a := angular j
    let M := polarM A a
    let B := polarB A a
    let J := polarJ A r
    let H s := T s + (B s).mulVec (t s)
    let N s := (M s).mulVec (t s)
    HasDerivAt t (J.mulVec (t r) + (facePolarP (M r) (B r)).mulVec T') r →
    HasDerivAt N ((2 : ℝ) • (B r)ᵀ.mulVec (deriv H r) - Jᵀ.mulVec (N r)) r ∧
      H r - (B r).mulVec ((M r)⁻¹.mulVec (N r)) = T r := by
  intro A a M B J H N ht
  have hDegree : (2 : ℝ) ≤ (j.degree : ℝ) := by exact_mod_cast hj
  have hA : 2 ≤ a := by
    dsimp [a, angular]
    nlinarith [mul_nonneg (sub_nonneg.mpr hDegree)
      (show 0 ≤ (j.degree : ℝ) + 3 by positivity)]
  exact facePolar_radial_read_at
    (isUnit_iff_ne_zero.mpr (facePolarDet_pos_of_strict A hStrict hr j hj).ne')
    (facePolarBackSubstitution A hStrict hr j hj).2.1
    (D.realize_polarM_derivative hχ hz hr hA)
    (((D.realize_polarB_contDiffAt hχ hz a hr).differentiableAt (by simp)).hasDerivAt)
    hT ht

end QG.Scalar.Laboratory
