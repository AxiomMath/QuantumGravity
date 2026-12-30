import QG.Scalar.Measurements.Survey.Rim.PilotRimShellConfigRead
import QG.Scalar.Measurements.Survey.Rim.PilotRimShellConfigMixed

/-! Bounds for the terms with differentiated value coefficients. -/

noncomputable section

namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.Geometry Set
open scoped Topology

open private RimJet rimPair rimRateForm rimRateForm_smooth rimRateDensity_hessian
  from QG.Scalar.Measurements.Survey.Rim.PilotRimShellConfigJet
open private rimConfigLocal from QG.Scalar.Measurements.Survey.Rim.PilotRimShellConfigRead

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000
set_option maxRecDepth 2048

private abbrev ValueDual := ValueCoordinates →L[ℝ] ℝ
private abbrev ValueHessian := ValueCoordinates →L[ℝ] ValueDual
private local instance : NormedAddCommGroup ValueDual := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ ValueDual := ContinuousLinearMap.toNormedSpace
private local instance : NormedAddCommGroup ValueHessian := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ ValueHessian := ContinuousLinearMap.toNormedSpace

private theorem abs_add_five (a b d e f : ℝ) : |a+b+d+e+f| ≤ |a|+|b|+|d|+|e|+|f| :=
  (abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)) le_rfl)

private theorem rimRateForm_onCompact (c : Constants) {S : Set ValueCoordinates}
    (hS : IsCompact S) (hP : ∀ z ∈ S, 0 < (DensityValues.ofCoords z).metric.det) :
    ∃ C ≥ (0:ℝ), ∀ i j z, z ∈ S →
      ‖fderiv ℝ (fun z => rimRateForm c z i j) z‖ ≤ C ∧
      ‖fderiv ℝ (fderiv ℝ (fun z => rimRateForm c z i j)) z‖ ≤ C := by
  classical
  have hBound (p : RateIndex × RateIndex) : ∃ C ≥ (0:ℝ), ∀ z ∈ S,
      ‖fderiv ℝ (fun z => rimRateForm c z p.1 p.2) z‖ ≤ C ∧
      ‖fderiv ℝ (fderiv ℝ (fun z => rimRateForm c z p.1 p.2)) z‖ ≤ C := by
    have h1 : ContinuousOn (fderiv ℝ (fun z => rimRateForm c z p.1 p.2)) S := by
      intro z hz
      exact ((rimRateForm_smooth c (hP z hz) 1 p.1 p.2).fderiv_right (m := 0)
        (by norm_num)).continuousAt.continuousWithinAt
    have h2 : ContinuousOn (fderiv ℝ (fderiv ℝ (fun z => rimRateForm c z p.1 p.2))) S := by
      intro z hz
      have h := (rimRateForm_smooth c (hP z hz) 2 p.1 p.2).fderiv_right (m := 1) (by norm_num)
      exact (h.fderiv_right (m := 0) (by norm_num)).continuousAt.continuousWithinAt
    obtain ⟨M,hM⟩ := hS.exists_bound_of_continuousOn h1
    obtain ⟨N,hN⟩ := hS.exists_bound_of_continuousOn h2
    exact ⟨max 0 (max M N),le_max_left _ _,fun z hz =>
      ⟨(hM z hz).trans ((le_max_left _ _).trans (le_max_right _ _)),
        (hN z hz).trans ((le_max_right _ _).trans (le_max_right _ _))⟩⟩
  choose C hC hRange using hBound
  use ∑ p, C p
  refine ⟨Finset.sum_nonneg fun p _ => hC p, ?_⟩
  intro i j z hz
  have hLe : C (i,j) ≤ ∑ p, C p :=
    Finset.single_le_sum (fun p _ => hC p) (Finset.mem_univ (i,j))
  exact ⟨(hRange (i,j) z hz).1.trans hLe, (hRange (i,j) z hz).2.trans hLe⟩

private def rimRatePrincipal (c : Constants) (p u v : RimJet) : ℝ :=
  rimPair c p.1 u.2 v.2 + rimPair c p.1 v.2 u.2

/-- A bounded value and rate set controls the exact lower-order Hessian.
Every remaining product contains one undifferentiated varied field. -/
theorem rimShell_configurationCoefficient (c : Constants) {S : Set ValueCoordinates}
    (hS : IsCompact S) (hP : ∀ z ∈ S, 0 < (DensityValues.ofCoords z).metric.det)
    {M : ℝ} (hM : 0 ≤ M) :
    ∃ C ≥ (0:ℝ), ∀ p : RimJet, p.1 ∈ S → ‖p.2‖ ≤ M →
      ∀ u v : RimJet, |rimConfigLocal c p u v - rimRatePrincipal c p u v| ≤
        C * (‖u.1‖*‖v.1‖ + ‖u.1‖*‖v.2‖ + ‖u.2‖*‖v.1‖) := by
  obtain ⟨A,hA,hCoeff⟩ := rimRateForm_onCompact c hS hP
  let n : ℝ := Fintype.card RateIndex
  refine ⟨n*n*(A*(M^2+2*M)),by positivity,?_⟩
  intro p hp hm u v
  set d := ‖u.1‖*‖v.1‖ + ‖u.1‖*‖v.2‖ + ‖u.2‖*‖v.1‖
  let L (i j : RateIndex) : ℝ :=
    let B := fun z => rimRateForm c z i j
    fderiv ℝ (fderiv ℝ B) p.1 u.1 v.1 * p.2 i * p.2 j
    + fderiv ℝ B p.1 v.1 * u.2 i * p.2 j + fderiv ℝ B p.1 v.1 * p.2 i * u.2 j
    + fderiv ℝ B p.1 u.1 * v.2 i * p.2 j + fderiv ℝ B p.1 u.1 * p.2 i * v.2 j
  rw [rimConfigLocal, rimRateDensity_hessian c (hP _ hp), rimRatePrincipal]
  change |(∑ i, ∑ j, L i j) + _ + _ - (_ + _)| ≤ _
  rw [show ∀ a b c : ℝ, a+b+c-(c+b) = a by intros; ring]
  have hEntry (b : RateIndex → ℝ) (i : RateIndex) : |b i| ≤ ‖b‖ := by
    simpa only [Real.norm_eq_abs] using norm_le_pi_norm b i
  have hTerm (i j : RateIndex) : |L i j| ≤ A*(M^2+2*M)*d := by
    let B := fun z => rimRateForm c z i j
    obtain ⟨h1,h2⟩ := hCoeff i j p.1 hp
    have hv (w : ValueCoordinates) : |fderiv ℝ B p.1 w| ≤ A * ‖w‖ := by
      rw [← Real.norm_eq_abs]
      exact ((fderiv ℝ B p.1).le_opNorm w).trans
        (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))
    have hvv : |fderiv ℝ (fderiv ℝ B) p.1 u.1 v.1| ≤ A * ‖u.1‖ * ‖v.1‖ := by
      rw [← Real.norm_eq_abs]
      exact ((fderiv ℝ (fderiv ℝ B) p.1 u.1).le_opNorm v.1).trans
        (mul_le_mul_of_nonneg_right
          (((fderiv ℝ (fderiv ℝ B) p.1).le_opNorm u.1).trans
            (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))) (norm_nonneg _))
    dsimp only [L]
    calc
      _ ≤ |fderiv ℝ (fderiv ℝ B) p.1 u.1 v.1| * |p.2 i| * |p.2 j| +
          |fderiv ℝ B p.1 v.1| * |u.2 i| * |p.2 j| +
          |fderiv ℝ B p.1 v.1| * |p.2 i| * |u.2 j| +
          |fderiv ℝ B p.1 u.1| * |v.2 i| * |p.2 j| +
          |fderiv ℝ B p.1 u.1| * |p.2 i| * |v.2 j| := by
        simp only [← abs_mul]
        exact abs_add_five _ _ _ _ _
      _ ≤ A * ‖u.1‖ * ‖v.1‖ * M * M +
          A * ‖v.1‖ * ‖u.2‖ * M + A * ‖v.1‖ * M * ‖u.2‖ +
          A * ‖u.1‖ * ‖v.2‖ * M + A * ‖u.1‖ * M * ‖v.2‖ := by
        have hp' (k : RateIndex) : |p.2 k| ≤ M := (hEntry p.2 k).trans hm
        gcongr <;> first | exact hvv | apply hv | apply hp' | apply hEntry
      _ ≤ _ := by
        have hCross := mul_nonneg (mul_nonneg hA (sq_nonneg M))
          (add_nonneg (mul_nonneg (norm_nonneg u.1) (norm_nonneg v.2))
            (mul_nonneg (norm_nonneg u.2) (norm_nonneg v.1)))
        have hValue := mul_nonneg (mul_nonneg hA (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hM))
          (mul_nonneg (norm_nonneg u.1) (norm_nonneg v.1))
        dsimp only [d]
        linarith only [show A*(M^2+2*M)*(‖u.1‖*‖v.1‖+‖u.1‖*‖v.2‖+‖u.2‖*‖v.1‖) -
          (A*‖u.1‖*‖v.1‖*M*M+A*‖v.1‖*‖u.2‖*M+A*‖v.1‖*M*‖u.2‖
            +A*‖u.1‖*‖v.2‖*M+A*‖u.1‖*M*‖v.2‖) =
          (A*M^2)*(‖u.1‖*‖v.2‖+‖u.2‖*‖v.1‖)+(A*(2*M))*(‖u.1‖*‖v.1‖) by ring,
          hCross, hValue]
  calc
    _ ≤ ∑ i : RateIndex, ∑ j : RateIndex, (A*(M^2+2*M)*d) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => hTerm i j)
    _ = _ := by simp [n]; ring


end QG.Scalar.Geometry.Dirichlet
