import QG.Scalar.Scattering.AnnularFrames.CellAnnularCommonMassMeasure

/-! The physical packet Jacobian cancels the boost half-density on coherent waves. -/

noncomputable section

open Filter Function MeasureTheory
open scoped Classical

namespace QG.Scalar.Scattering.AnnularFrame
open ScalarModel Boson Canonical.LogMass

open private transform_forward from QG.Boson.Boost
open private spinAction_componentTransport from QG.Scalar.Scattering.LateTime.Groups.LogMassSpin

private theorem coherentBoostLeg (c : Constants) (A : Lorentz) (f : Amp)
    {p : Space3} (hp : p ≠ 0) (a : Component) :
    (Real.sqrt ((2 * Real.pi) ^ 3 * 2 * ‖momentumMap A p‖ / c.hbar ^ 3) : ℂ) *
        transformAmp A f (c.hbar⁻¹ • momentumMap A p) a =
      (Real.sqrt ((2 * Real.pi) ^ 3 * 2 * ‖p‖ / c.hbar ^ 3) : ℂ) *
        spinAction (componentTransport A.L (c.hbar⁻¹ • p)) (f (c.hbar⁻¹ • p)) a := by
  have hi : 0 < c.hbar⁻¹ := inv_pos.mpr c.quantum
  have hbar : 0 < c.hbar := c.quantum
  have hn : 0 < ‖momentumMap A p‖ := norm_pos_iff.mpr (momentum_ne_zero A hp)
  rw [← momentumMap_smul_positive A hi, transform_forward, ← spinAction_componentTransport]
  rw [momentumMap_smul_positive A hi]
  simp only [norm_smul, Real.norm_of_nonneg hi.le]
  have hd : c.hbar⁻¹ * ‖p‖ / (c.hbar⁻¹ * ‖momentumMap A p‖) =
      ‖p‖ / ‖momentumMap A p‖ := by
    rw [mul_div_mul_left _ _ hi.ne']
  rw [hd, ← mul_assoc, ← Complex.ofReal_mul, ← Real.sqrt_mul (by positivity)]
  congr 2
  field_simp [hn.ne', c.quantum.ne']

theorem invariant_coherentBoost (c : Constants) (A : Lorentz) (f : Amp)
    {n : ℕ} {p : Shell n} (hp : ∀ l, p l ≠ 0) :
    invariant c (exponentialSector (transformAmp A f) n) (momentumMap A ∘ p) =
      transport A.L p (invariant c (exponentialSector f n) p) := by
  rw [← transport_lorentz_smul_momenta A (inv_pos.mpr c.quantum) p]
  funext a
  simp only [invariant, jac, exponentialSector, Complex.ofReal_prod, comp_apply, Pi.smul_apply]
  rw [← mul_div_assoc, ← Finset.prod_mul_distrib]
  simp_rw [coherentBoostLeg c A f (hp _) _]
  rw [Finset.prod_mul_distrib, mul_div_assoc]
  simp only [spinAction, Fintype.prod_sum, transport, Pi.smul_apply]
  rw [Finset.sum_div, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by
    simp only [Finset.prod_mul_distrib, invariant, jac, exponentialSector, Complex.ofReal_prod,
      Pi.smul_apply]
    ring

end QG.Scalar.Scattering.AnnularFrame
