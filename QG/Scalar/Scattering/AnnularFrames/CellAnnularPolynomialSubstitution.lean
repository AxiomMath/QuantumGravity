import QG.Scalar.Scattering.AnnularFrames.CellAnnularShellPolynomials

/-! Degree control for simultaneous Cartesian linear substitutions. -/

noncomputable section

open MvPolynomial MeasureTheory Set
open scoped Classical ComplexConjugate

namespace QG.Scalar.Scattering.AnnularFrame

open ScalarModel
open private ShellIndex ShellPolynomial shellBall shellCoordinate shellPolynomialFunction
  from QG.Scalar.Scattering.AnnularFrames.CellAnnularShellPolynomials
open private conjugate_polynomialEvaluation from QG.Scalar.Scattering.AnnularFrames.CellAnnularPolynomialDensity

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

private theorem totalDegree_aeval_le {α β : Type*} (f : α → MvPolynomial β ℂ)
    (hf : ∀ i, (f i).totalDegree ≤ 1) (p : MvPolynomial α ℂ) :
    (aeval f p).totalDegree ≤ p.totalDegree := by
  conv_lhs => rw [p.as_sum, map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
  rw [aeval_monomial]
  change (C (p.coeff m) * m.prod fun i a => f i ^ a).totalDegree ≤ p.totalDegree
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  change ((m.support.prod fun i => f i ^ m i)).totalDegree ≤ p.totalDegree
  refine (totalDegree_finsetProd _ _).trans ?_
  calc
    _ ≤ ∑ i ∈ m.support, m i := Finset.sum_le_sum fun i _ => by
      have hi := Nat.mul_le_mul_left (m i) (hf i)
      rw [mul_one] at hi
      exact (totalDegree_pow _ _).trans hi
    _ ≤ p.totalDegree := Finset.le_sup (f := fun s : α →₀ ℕ => s.sum fun _ a => a) hm

private def unitShell (n : ℕ) (i : ShellIndex n) : Shell n :=
  Pi.single i.1 (EuclideanSpace.single i.2 1)

private theorem shell_coordinate_expansion (n : ℕ) (k : Shell n) :
    ∑ i : ShellIndex n, k i.1 i.2 • unitShell n i = k := by
  funext j
  apply PiLp.ext
  intro l
  simp [unitShell, Fintype.sum_prod_type, Pi.smul_apply, Pi.single_apply]

private def shellLinearCoordinate {n : ℕ} (A : Shell n →ₗ[ℝ] Shell n) (i : ShellIndex n) :
    ShellPolynomial n :=
  ∑ j : ShellIndex n, C (A (unitShell n j) i.1 i.2 : ℂ) * X j

/-- Pull back a Cartesian polynomial along a real linear shell map. -/
def shellPolynomialPullback {n : ℕ} (A : Shell n →ₗ[ℝ] Shell n) :
    ShellPolynomial n →ₐ[ℂ] ShellPolynomial n :=
  aeval (shellLinearCoordinate A)

theorem shellPolynomialPullback_degree {n : ℕ} (A : Shell n →ₗ[ℝ] Shell n)
    (p : ShellPolynomial n) : (shellPolynomialPullback A p).totalDegree ≤ p.totalDegree := by
  apply totalDegree_aeval_le
  intro i
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun j _ => ?_)
  exact (totalDegree_mul _ _).trans (by rw [totalDegree_C, totalDegree_X, zero_add])

theorem shellPolynomialPullback_eval {n : ℕ} (A : Shell n →ₗ[ℝ] Shell n)
    (p : ShellPolynomial n) (k : Shell n) :
    eval (fun i => (k i.1 i.2 : ℂ)) (shellPolynomialPullback A p) =
      eval (fun i => (A k i.1 i.2 : ℂ)) p := by
  have h : (aeval (fun i : ShellIndex n => (k i.1 i.2 : ℂ))).comp (shellPolynomialPullback A) =
      aeval (fun i => (A k i.1 i.2 : ℂ)) := by
    apply algHom_ext
    intro i
    simp only [AlgHom.comp_apply, shellPolynomialPullback, aeval_X]
    have hk : A k = ∑ j : ShellIndex n, k j.1 j.2 • A (unitShell n j) := by
      conv_lhs => rw [← shell_coordinate_expansion n k, map_sum]
      simp only [map_smul]
    let L : Shell n →ₗ[ℝ] ℝ :=
      { toFun := fun k => k i.1 i.2
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have he : (A k i.1 i.2 : ℂ) =
        ∑ j : ShellIndex n, (A (unitShell n j) i.1 i.2 : ℂ) * (k j.1 j.2 : ℂ) := by
      change (L (A k) : ℂ) = _
      rw [hk, map_sum, Complex.ofReal_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [map_smul, smul_eq_mul, Complex.ofReal_mul, mul_comm]
      rfl
    simpa [shellLinearCoordinate] using he.symm
  have hp := DFunLike.congr_fun h p
  simpa only [AlgHom.comp_apply, aeval_eq_eval] using hp

theorem shellPolynomialLp_pullback_ae {n r : ℕ} (A : Shell n ≃ₗᵢ[ℝ] Shell n)
    (hA : MeasurePreserving A volume volume) (p : ShellPolynomial n) :
    shellPolynomialLp n r (shellPolynomialPullback A.toLinearEquiv.toLinearMap p)
      =ᵐ[volume] fun k => shellPolynomialLp n r p (A k) := by
  filter_upwards [shellPolynomialLp_ae n r (shellPolynomialPullback A.toLinearEquiv.toLinearMap p),
    hA.quasiMeasurePreserving.ae (shellPolynomialLp_ae n r p)] with k h₁ h₂
  change shellPolynomialLp n r p (A k) = shellPolynomialFunction n r p (A k) at h₂
  rw [h₁, h₂]
  have h : A k ∈ shellBall n r ↔ k ∈ shellBall n r := by
    simp [shellBall, Metric.mem_closedBall, dist_zero_right]
  unfold shellPolynomialFunction
  by_cases hk : k ∈ shellBall n r
  · rw [indicator_of_mem hk, indicator_of_mem (h.mpr hk)]
    simp only [compactPolynomialEvaluation_apply]
    exact shellPolynomialPullback_eval A.toLinearEquiv.toLinearMap p k
  · rw [indicator_of_notMem hk, indicator_of_notMem (fun hAk => hk (h.mp hAk))]

theorem shellPolynomialLp_conjugate_ae {n r : ℕ} (p : ShellPolynomial n) :
    shellPolynomialLp n r (map (starRingEnd ℂ) p) =ᵐ[volume] fun k => conj (shellPolynomialLp n r p k) := by
  filter_upwards [shellPolynomialLp_ae n r (map (starRingEnd ℂ) p), shellPolynomialLp_ae n r p]
    with k h₁ h₂
  rw [h₁, h₂]
  by_cases hk : k ∈ shellBall n r
  · unfold shellPolynomialFunction
    rw [indicator_of_mem hk, indicator_of_mem hk, conjugate_polynomialEvaluation]
    rfl
  · simp [shellPolynomialFunction, hk]

end QG.Scalar.Scattering.AnnularFrame
