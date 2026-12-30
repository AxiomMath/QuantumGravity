import QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterGraphFlux
import Mathlib.Analysis.Matrix.Normed

/-! Uniform background and remainder bounds on an areal graph triangle. -/

noncomputable section

open Set QG.ScalarModel.Null
open scoped ContDiff Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open private angularSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private seedUpper_sliceSmooth from QG.Scalar.Measurements.NullFaces.Charts.SeedUpperBondi

set_option autoImplicit false
set_option maxHeartbeats 1000000

private theorem seedMaster_graphEntry_le (A : Block2) (i j : Fin 2) : |A i j| ≤ ‖A‖ := by
  let v : PiLp 2 (fun _ : Fin 2 => PiLp 2 (fun _ : Fin 2 => ℝ)) :=
    WithLp.toLp 2 (fun i => WithLp.toLp 2 (A i))
  rw [← Real.norm_eq_abs]
  change ‖v i j‖ ≤ ‖v‖
  exact (PiLp.norm_apply_le (v i) j).trans (PiLp.norm_apply_le v i)

/-- Choose a common coefficient bound on a compact subrectangle before
choosing the graph slope. The matrix bounds hold on the entire compact
inverse-angular interval, including its zero endpoint. -/
theorem seedMaster_graphBounds {U I : Set ℝ} {R : ℝ}
    (hU : IsOpen U) (hI : IsOpen I) (hZero : 0 ∈ U) (hR : 0 < R) (hRadial : Icc 0 R ⊆ I)
    (D k R₀ R₁ R₂ : QuotientPoint → ℝ) (A Z : ℝ × QuotientPoint → Block2)
    (hD : ContDiffOn ℝ ∞ D (U ×ˢ I)) (hk : ContDiffOn ℝ ∞ k (U ×ˢ I))
    (hPositive : ∀ p ∈ U ×ˢ (I ∩ Ici 0), 0 < D p ∧ 0 < k p)
    (hR₀ : ContinuousOn R₀ (U ×ˢ I)) (hR₁ : ContinuousOn R₁ (U ×ˢ I))
    (hR₂ : ContinuousOn R₂ (U ×ˢ I))
    (hA : ContinuousOn A (Icc 0 (1/6 : ℝ) ×ˢ (U ×ˢ (I ∩ Ici 0))))
    (hZ : ContinuousOn Z (Icc 0 (1/6 : ℝ) ×ˢ (U ×ˢ (I ∩ Ici 0)))) :
    ∃ M ≥ (1 : ℝ), ∃ s > (0 : ℝ), s * (32 * M^2) ≤ 1/2 ∧ seedMasterGraphTriangle s R ⊆ U ×ˢ I ∧
      ∀ p ∈ seedMasterGraphTriangle s R,
        (M⁻¹ ≤ D p ∧ D p ≤ M) ∧ (M⁻¹ ≤ k p ∧ k p ≤ M) ∧
        |angularSliceDeriv D p| ≤ M ∧ |angularSliceDeriv k p| ≤ M ∧
        |R₀ p| ≤ M ∧ |R₁ p| ≤ M ∧ |R₂ p| ≤ M ∧
        ∀ q ∈ Icc 0 (1/6 : ℝ), ∀ i j, |A (q,p) i j| ≤ M ∧ |Z (q,p) i j| ≤ M := by
  obtain ⟨L,T,hZeroClosed,hNear,hUClosed⟩ := exists_Icc_mem_subset_of_mem_nhds (hU.mem_nhds hZero)
  have hT : 0 < T := by
    have hInt := mem_interior_iff_mem_nhds.mpr hNear
    rw [interior_Icc] at hInt
    exact hInt.2
  let K : Set QuotientPoint := Icc 0 T ×ˢ Icc 0 R
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hKSub {p : QuotientPoint} (hp : p ∈ K) : p ∈ U ×ˢ (I ∩ Ici 0) :=
    ⟨hUClosed ⟨hZeroClosed.1.trans hp.1.1,hp.1.2⟩,hRadial hp.2,hp.2.1⟩
  have hKI : K ⊆ U ×ˢ I := fun _ hp => ⟨(hKSub hp).1,(hKSub hp).2.1⟩
  let P : Set (ℝ × QuotientPoint) := Icc 0 (1/6 : ℝ) ×ˢ K
  have hP : IsCompact P := isCompact_Icc.prod hK
  have hPSub : P ⊆ Icc 0 (1/6 : ℝ) ×ˢ (U ×ˢ (I ∩ Ici 0)) :=
    fun _ hx => ⟨hx.1,hKSub hx.2⟩
  let scalarSize (p : QuotientPoint) :=
    max |(D p)⁻¹| (max |D p| (max |(k p)⁻¹| (max |k p|
      (max |angularSliceDeriv D p| (max |angularSliceDeriv k p| (max |R₀ p| (max |R₁ p| |R₂ p|)))))))
  have hScalarSize : ContinuousOn scalarSize K := by
    have hDc := hD.continuousOn.mono hKI
    have hkc := hk.continuousOn.mono hKI
    have hDi := hDc.inv₀ fun p hp => (hPositive p (hKSub hp)).1.ne'
    have hki := hkc.inv₀ fun p hp => (hPositive p (hKSub hp)).2.ne'
    have hDu := ((seedUpper_sliceSmooth (hU.prod hI) hD).1.continuousOn).mono hKI
    have hku := ((seedUpper_sliceSmooth (hU.prod hI) hk).1.continuousOn).mono hKI
    exact hDi.abs.sup' (hDc.abs.sup' (hki.abs.sup' (hkc.abs.sup'
      (hDu.abs.sup' (hku.abs.sup' ((hR₀.mono hKI).abs.sup' ((hR₁.mono hKI).abs.sup' (hR₂.mono hKI).abs)))))))
  obtain ⟨mScalar,hmScalar⟩ := hK.exists_bound_of_continuousOn hScalarSize
  let matrixSize (x : ℝ × QuotientPoint) := max ‖A x‖ ‖Z x‖
  have hMatrixSize : ContinuousOn matrixSize P := (hA.mono hPSub).norm.sup' (hZ.mono hPSub).norm
  obtain ⟨mMatrix,hmMatrix⟩ := hP.exists_bound_of_continuousOn hMatrixSize
  let M := max 1 (max mScalar mMatrix)
  have hM : 1 ≤ M := le_max_left _ _
  have hMPos : 0 < M := zero_lt_one.trans_le hM
  let s := min (T / R) ((1/2) / (32 * M^2))
  have hs : 0 < s := lt_min (div_pos hT hR) (by positivity)
  have hsSmall : s * (32 * M^2) ≤ 1/2 :=
    (le_div_iff₀ (by positivity : 0 < 32 * M^2)).mp (min_le_right _ _)
  have hsRadius : s * R ≤ T := (le_div_iff₀ hR).mp (min_le_left _ _)
  have hTriangle : seedMasterGraphTriangle s R ⊆ K := by
    intro p hp
    exact ⟨⟨hp.2.1, hp.2.2.trans ((mul_le_mul_of_nonneg_left (sub_le_self R hp.1.1) hs.le).trans hsRadius)⟩,hp.1⟩
  refine ⟨M,hM,s,hs,hsSmall,hTriangle.trans hKI,?_⟩
  intro p hp
  have hpK := hTriangle hp
  have hScalar : scalarSize p ≤ M := (le_abs_self _).trans
    ((by simpa only [Real.norm_eq_abs] using hmScalar p hpK : |scalarSize p| ≤ mScalar).trans
      ((le_max_left mScalar mMatrix).trans (le_max_right 1 _)))
  have hScalarEach := hScalar
  dsimp only [scalarSize] at hScalarEach
  simp only [max_le_iff] at hScalarEach
  obtain ⟨hDi,hDUpper,hKi,hKUpper,hDu,hKu,h₀,h₁,h₂⟩ := hScalarEach
  have hPos := hPositive p (hKSub hpK)
  have hDLower : M⁻¹ ≤ D p := (inv_le_comm₀ hMPos hPos.1).2 ((le_abs_self _).trans hDi)
  have hKLower : M⁻¹ ≤ k p := (inv_le_comm₀ hMPos hPos.2).2 ((le_abs_self _).trans hKi)
  refine ⟨⟨hDLower,(le_abs_self _).trans hDUpper⟩,⟨hKLower,(le_abs_self _).trans hKUpper⟩,
    hDu,hKu,h₀,h₁,h₂,?_⟩
  intro q hq i j
  have hMatrix : matrixSize (q,p) ≤ M := (le_abs_self _).trans
    ((by simpa only [Real.norm_eq_abs] using hmMatrix (q,p) ⟨hq,hpK⟩ : |matrixSize (q,p)| ≤ mMatrix).trans
      ((le_max_right mScalar mMatrix).trans (le_max_right 1 _)))
  have hANorm : ‖A (q,p)‖ ≤ M := (le_max_left _ _).trans hMatrix
  have hZNorm : ‖Z (q,p)‖ ≤ M := (le_max_right _ _).trans hMatrix
  exact ⟨(seedMaster_graphEntry_le _ i j).trans hANorm,(seedMaster_graphEntry_le _ i j).trans hZNorm⟩

end QG.Scalar.Laboratory
