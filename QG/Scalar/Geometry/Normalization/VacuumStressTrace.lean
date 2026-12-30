import QG.Scalar.Geometry.Normalization.ScalarVacuumPrerequisites
import QG.Scalar.Geometry.Dirichlet.AuxSobolev
import QG.Geometry.Constraints.WeightedHessian
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! A weakly divergence-free L¹ stress has zero integrated diagonal.
The test vectors are the original coordinate dilations with smooth expanding cutoffs. -/

noncomputable section
open Filter MeasureTheory Metric Set
open scoped ContDiff ENNReal Topology
namespace QG.Scalar.Geometry
open QG.ScalarModel QG.Geometry

open private sobolevCutoff_partialD_dilate sobolevCutoff_partialD_zero
  from QG.Scalar.Geometry.Dirichlet.AuxSobolev
open private partialD_fourth from QG.Scalar.Geometry.MassVariation.MassRayConformalPolynomial
open private eq_limit_of_partialD_eq_zero from QG.Scalar.Geometry.Spacetime.ConformalVacuumRigidity

private def traceTest (n : ℕ) (i : Axis) : Function3 :=
  fun x => sobolevCutoff n x * x i

private theorem partialD_coordinate (i j : Axis) (x : Space3) :
    partialD (fun y : Space3 => y i) j x = kr i j := by
  change fderiv ℝ (EuclideanSpace.proj i) x (axis j) = _
  rw [ContinuousLinearMap.fderiv]
  simp [axis, kr]

private theorem traceTest_contDiff (n : ℕ) (i : Axis) : ContDiff ℝ ∞ (traceTest n i) := by
  have hcoord : ContDiff ℝ ∞ (fun x : Space3 => x i) :=
    (EuclideanSpace.proj i : Space3 →L[ℝ] ℝ).contDiff
  exact (sobolevCutoff n).contDiff.mul hcoord

private theorem traceTest_compact (n : ℕ) (i : Axis) : HasCompactSupport (traceTest n i) :=
  (sobolevCutoff n).hasCompactSupport.mul_right

private theorem traceTest_partialD (n : ℕ) (i j : Axis) (x : Space3) :
    partialD (traceTest n i) j x =
      sobolevCutoff n x * kr i j + x i * partialD (sobolevCutoff n) j x := by
  have hd : DifferentiableAt ℝ (fun y : Space3 => y i) x :=
    (EuclideanSpace.proj i : Space3 →L[ℝ] ℝ).differentiableAt
  unfold traceTest
  have hb : DifferentiableAt ℝ (⇑(sobolevCutoff n) : Function3) x :=
    ((sobolevCutoff n).contDiff (n := 1)).differentiable one_ne_zero x
  rw [partialD_mul hb hd, partialD_coordinate]

private theorem baseCutoff_partialD_zero {y : Space3} (hy : 2 < ‖y‖) (j : Axis) :
    partialD (sobolevCutoff 0) j y = 0 := by
  have hMem : y ∈ (closedBall (0 : Space3) 2)ᶜ := by
    simpa [mem_closedBall_iff_norm] using hy
  have hZero : (⇑(sobolevCutoff 0) : Function3) =ᶠ[𝓝 y] 0 := by
    filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hMem] with z hz
    have hdist : (sobolevCutoff 0).rOut ≤ dist z 0 := by
      simp only [mem_compl_iff, mem_closedBall, not_le] at hz
      simpa [sobolevCutoff, sobolevRadius] using hz.le
    exact (sobolevCutoff 0).zero_of_le_dist hdist
  simp [partialD, hZero.fderiv_eq]

private theorem traceTest_partialD_bound (j : Axis) :
    ∃ C ≥ (0 : ℝ), ∀ n i x, ‖partialD (traceTest n i) j x‖ ≤ C := by
  have hk := (sobolevCutoff 0).hasCompactSupport.fderiv_apply ℝ (axis j)
  obtain ⟨M, hM⟩ := hk.exists_bound_of_continuous
    (partialD_continuous (sobolevCutoff 0).contDiff j)
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  refine ⟨1 + 2 * M, by linarith, fun n i x => ?_⟩
  let R := sobolevRadius n
  let y := R⁻¹ • x
  have hpos : 0 < R := sobolevRadius_pos n
  have hFirst : ‖sobolevCutoff n x * kr i j‖ ≤ 1 := by
    rw [norm_mul, Real.norm_of_nonneg ((sobolevCutoff n).nonneg' x)]
    by_cases hij : i = j
    · simpa [kr, hij] using (sobolevCutoff n).le_one (x := x)
    · simp [kr, hij]
  have hSecond : ‖x i * partialD (sobolevCutoff n) j x‖ ≤ 2 * M := by
    rw [sobolevCutoff_partialD_dilate]
    change ‖x i * (R⁻¹ * partialD (sobolevCutoff 0) j y)‖ ≤ _
    by_cases hy : ‖y‖ ≤ 2
    · have hXi : ‖x i‖ * R⁻¹ ≤ 2 := by
        calc
          ‖x i‖ * R⁻¹ ≤ ‖x‖ * R⁻¹ :=
            mul_le_mul_of_nonneg_right (PiLp.norm_apply_le x i) (inv_nonneg.mpr hpos.le)
          _ = ‖y‖ := by rw [show y = R⁻¹ • x from rfl, norm_smul, Real.norm_of_nonneg
            (inv_nonneg.mpr hpos.le), mul_comm]
          _ ≤ 2 := hy
      rw [norm_mul, norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), ← mul_assoc]
      exact mul_le_mul hXi (hM y) (norm_nonneg _) (by norm_num)
    · rw [baseCutoff_partialD_zero (lt_of_not_ge hy) j]
      simpa using mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hM₀
  rw [traceTest_partialD]
  exact (norm_add_le _ _).trans (add_le_add hFirst hSecond)

/-- Each integrated diagonal entry of a Lebesgue-integrable stress
vanishes if its rows have distributional divergence zero on smooth
compactly supported tests. -/
theorem integral_diagonal_eq_zero_of_weak_stress
    (T : Space3 → Mat3) (hT : ∀ i j, Integrable (fun x => T x i j))
    (hWeak : ∀ (i : Axis) (φ : Function3), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∑ j, (∫ x, T x i j * partialD φ j x) = 0) (i : Axis) :
    (∫ x, T x i i) = 0 := by
  have hδ (j : Axis) (x : Space3) : Tendsto (fun n => partialD (traceTest n i) j x)
      atTop (𝓝 (kr i j)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_in_sobolevBall x] with n hn
    rw [traceTest_partialD, sobolevCutoff_partialD_zero hn j,
      (sobolevCutoff n).one_of_mem_closedBall (ball_subset_closedBall hn)]
    ring
  have hlim (j : Axis) : Tendsto (fun n => ∫ x, T x i j * partialD (traceTest n i) j x)
      atTop (𝓝 (∫ x, T x i j * kr i j)) := by
    obtain ⟨C, _, hC⟩ := traceTest_partialD_bound j
    apply tendsto_integral_of_dominated_convergence (fun x => ‖T x i j‖ * C)
    · exact fun n => (hT i j).aestronglyMeasurable.mul
        ((partialD_continuous ((traceTest_contDiff n i).of_le (by simp)) j).aestronglyMeasurable)
    · exact (hT i j).norm.mul_const C
    · exact fun n => .of_forall fun x => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hC n i x) (norm_nonneg _)
    · exact .of_forall fun x => tendsto_const_nhds.mul (hδ j x)
  have hz : (∑ j, ∫ x, T x i j * kr i j) = 0 :=
    tendsto_nhds_unique (tendsto_finsetSum Finset.univ fun j _ => hlim j)
      (tendsto_const_nhds.congr fun n => (hWeak i (traceTest n i)
        (traceTest_contDiff n i) (traceTest_compact n i)).symm)
  have he (j : Axis) : (∫ x, T x i j * kr i j) = if i = j then (∫ x, T x i j) else 0 := by
    by_cases hij : i = j <;> simp [kr, hij]
  simp_rw [he] at hz
  simpa using hz

def scalarStress (g : Vector3) (x : Space3) : Mat3 :=
  Matrix.of fun i j => g i x * g j x - (∑ k, (g k x)^2) * kr i j / 2

/-- Once the finite-energy stress of the root is weakly divergence
free, the conformal metric has its constant unit value. Only the
positive region needs the pointwise gradient agreement. -/
theorem conformal_eq_one_of_root_weak_stress {h : Function3}
    (hs : ContDiff ℝ 1 h) (hn : ∀ x, 0 ≤ h x)
    (hEnd : Tendsto h (Bornology.cobounded Space3) (𝓝 1))
    (g : Vector3) (hG : ∀ i, MemLp (g i) 2 volume)
    (hDer : ∀ i x, 0 < h x → g i x = partialD (fun y => h y ^ ((4 : ℝ)⁻¹)) i x)
    (hWeak : ∀ (i : Axis) (φ : Function3), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∑ j, (∫ x, scalarStress g x i j * partialD φ j x) = 0) :
    h = 1 := by
  let E : Function3 := fun x => ∑ k, (g k x)^2
  have hGi (i : Axis) : Integrable (fun x => (g i x)^2) := by
    exact (memLp_two_iff_integrable_sq (hG i).aestronglyMeasurable).1 (hG i)
  have hEi : Integrable E := integrable_finsetSum Finset.univ fun i _ => hGi i
  have hEn (x : Space3) : 0 ≤ E x := Finset.sum_nonneg fun i _ => sq_nonneg (g i x)
  have hTi (i j : Axis) : Integrable (fun x => scalarStress g x i j) := by
    change Integrable (fun x => g i x * g j x - E x * kr i j / 2)
    exact ((hG i).integrable_mul (hG j)).sub ((hEi.mul_const (kr i j)).div_const 2)
  have hD (i : Axis) : (∫ x, scalarStress g x i i) = 0 :=
    integral_diagonal_eq_zero_of_weak_stress _ hTi hWeak i
  have hD' (i : Axis) : (∫ x, (g i x)^2) - (∫ x, E x) / 2 = 0 := by
    have hDiag := hD i
    change (∫ x, g i x * g i x - E x * kr i i / 2) = 0 at hDiag
    rw [show kr i i = (1 : ℝ) by simp [kr]] at hDiag
    simp only [mul_one, ← pow_two] at hDiag
    rw [integral_sub (hGi i) (hEi.div_const 2), integral_div] at hDiag
    exact hDiag
  have hE₀ : (∫ x, E x) = 0 := by
    have hSum : (∫ x, E x) = ∑ i, ∫ x, (g i x)^2 := by
      exact integral_finsetSum Finset.univ fun i _ => hGi i
    have hEq (i : Axis) : (∫ x, (g i x)^2) = (∫ x, E x) / 2 := by linarith [hD' i]
    simp only [hEq, Fin.sum_univ_three] at hSum
    linarith only [hSum]
  have hEae := (integral_eq_zero_iff_of_nonneg hEn hEi).mp hE₀
  have hGae (i : Axis) : g i =ᵐ[volume] 0 := by
    filter_upwards [hEae] with x hx
    have he : (g i x)^2 ≤ E x := Finset.single_le_sum
      (f := fun j => (g j x)^2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    change E x = 0 at hx
    change g i x = 0
    nlinarith only [he, hx]
  apply eq_limit_of_partialD_eq_zero hs _ hEnd
  intro i
  refine Measure.eq_of_ae_eq (μ := volume) ?_ (partialD_continuous hs i) continuous_const
  filter_upwards [hGae i] with x hx
  change partialD h i x = 0
  by_cases hp : 0 < h x
  · let u : Function3 := fun y => h y ^ ((4 : ℝ)⁻¹)
    have hu₄ : (fun y => u y ^ 4) = h := by
      funext y
      change (h y ^ ((4 : ℝ)⁻¹)) ^ (4 : ℕ) = h y
      rw [← Real.rpow_natCast, show (↑(4 : ℕ) : ℝ) = 4 by norm_num,
        ← Real.rpow_mul (hn y), inv_mul_cancel₀ (by norm_num : (4 : ℝ) ≠ 0), Real.rpow_one]
    have hdu : DifferentiableAt ℝ u x :=
      (hs.differentiable one_ne_zero x).rpow_const (Or.inl hp.ne')
    have hd : partialD u i x = 0 := (hDer i x hp).symm.trans hx
    rw [← hu₄, partialD_fourth hdu, hd, mul_zero]
  · exact partialD_zero_of_nonnegative_zero hn (le_antisymm (le_of_not_gt hp) (hn x)) i

end QG.Scalar.Geometry
