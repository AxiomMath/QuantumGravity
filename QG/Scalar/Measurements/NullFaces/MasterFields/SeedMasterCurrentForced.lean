import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterCurrent

/-! A constant shift of the finite-mode energy absorbs the forcing error. -/

noncomputable section

open QG.ScalarModel.Null
open scoped BigOperators ContDiff

namespace QG.Scalar.Laboratory

open private angularSliceDeriv radialSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet

set_option autoImplicit false

/-- The energy shifted by `s*H` absorbs the additive error `H` in the
summed residual square bound. The shifted energy and flux are `C¹`. -/
theorem seedMasterCurrent_forced {ι : Type*} [Fintype ι] (D k : QuotientPoint → ℝ)
    (a : ι → ℝ) (B s H : ℝ) (Y : ι → QuotientPoint → ℝ) {p : QuotientPoint} (hr : 0 < p.2)
    (hB : 1 ≤ B) (hD : B⁻¹ ≤ D p ∧ D p ≤ B) (hk : B⁻¹ ≤ k p ∧ k p ≤ B)
    (hs : 0 < s) (hsB : s*B ≤ 1/2) (hH : 0 ≤ H) (ha : ∀ i, 0 ≤ a i)
    (hDdiff : ContDiffAt ℝ 1 D p) (hkdiff : ContDiffAt ℝ 1 k p)
    (hYdiff : ∀ i, ContDiffAt ℝ 2 (Y i) p) (hDu : |angularSliceDeriv D p| ≤ B)
    (hku : |angularSliceDeriv k p| ≤ B)
    (hRes : ∑ i, (seedMasterResidual D k (a i) (Y i) p)^2 ≤
      B * (∑ i, ((Y i p)^2+(radialSliceDeriv (Y i) p)^2)) + H) :
    let E (q : QuotientPoint) := (∑ i, seedMasterEnergy D k (a i) (Y i) q)+s*H
    let F (q : QuotientPoint) := ∑ i, seedMasterFlux D (Y i) q
    ContDiffAt ℝ 1 E p ∧ ContDiffAt ℝ 1 F p ∧
      |angularSliceDeriv E p + radialSliceDeriv F p| ≤ ((3*B+2)/s)*(E p+s*F p) := by
  intro E F
  let Ebase (q : QuotientPoint) := ∑ i, seedMasterEnergy D k (a i) (Y i) q
  have hCurr (i : ι) := seedMasterCurrent_identity D k (a i) (Y i) hr hDdiff hkdiff (hYdiff i)
  have hEbase : ContDiffAt ℝ 1 Ebase p := ContDiffAt.sum fun i _ => (hCurr i).1
  have hF : ContDiffAt ℝ 1 F p := ContDiffAt.sum fun i _ => (hCurr i).2.1
  have hShift : angularSliceDeriv E p = angularSliceDeriv Ebase p :=
    deriv_add_const (s*H)
  have hMin : min (1/(2*B)) s = s := by
    apply min_eq_right
    exact (le_div_iff₀ (by linarith : 0 < 2*B)).2 (by nlinarith only [hsB])
  have hDiv : |angularSliceDeriv Ebase p + radialSliceDeriv F p| ≤
      ((3*B+2)/s)*(Ebase p+s*F p)+2*H := by
    simpa only [hMin] using seedMasterCurrent_divergence_error D k a B s H Y hr hB hD hk hs hsB ha
      hDdiff hkdiff hYdiff hDu hku hRes
  refine ⟨hEbase.add contDiffAt_const,hF,?_⟩
  rw [hShift]
  apply hDiv.trans
  calc
    _ ≤ ((3*B+2)/s)*(Ebase p+s*F p)+(3*B+2)*H := by
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (by linarith) hH)
    _ = _ := by
      change ((3*B+2)/s)*(Ebase p+s*F p)+(3*B+2)*H = ((3*B+2)/s)*(Ebase p+s*H+s*F p)
      field_simp [hs.ne']
      ring

end QG.Scalar.Laboratory
