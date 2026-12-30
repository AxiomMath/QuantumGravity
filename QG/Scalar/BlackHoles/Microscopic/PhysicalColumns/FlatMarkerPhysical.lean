import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.FlatMarkerEnvelope
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalCopyTrueMarker
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalFillingGraph

/-! The flat centre marginal after the original copy-true dilation. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.Scalar.Binding QG.Scalar.Laboratory
open scoped Classical InnerProductSpace

namespace QG.Scalar.Microscopic.FlatMarkerPhysical

open FlatMarkerEnvelope
open PhysicalCopyTrueMarker (dilation dilation_pos referenceScale referenceRadius profileConstants profileLength)
open PhysicalFillingGeometry (scale markerWindow)
open private markerJacobian markerJacobian_pos markerLength_pos markerPhysicalValue
  from QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateMarkerPhysical
open private markerRelativeMeasurable from QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateCorrelatedMarker
open QG.Scalar.Binding.PressureFillingMomentumBump (momentumBump_pos_iff)

def scalar (d : Constants) (a ρ : ℝ) (k : Shell 3) : ℝ :=
  Real.sqrt (markerJacobian d) * oneDateMarkerWave a (flatEnvelope ρ) (d.length • k)

def physical (d : Constants) (a ρ : ℝ) : Sector 3 :=
  vacancyScalarSector (fun k => (scalar d a ρ k : ℂ))

def coefficient (c : Constants) {q : ℕ} (hq : 0 < q) (τ : ℝ) : Sector 3 :=
  physical (profileConstants c hq) (referenceScale q) (referenceRadius q τ)

theorem coefficient_support (c : Constants) {q : ℕ} (hq : 0 < q) {τ C : ℝ}
    (hτ : τ ≤ 1 / 8) (hC : 1 ≤ C)
    (hw : referenceRadius q τ ≤ (20 * referenceScale q ^ (3 / 4 : ℝ))⁻¹)
    {k : Shell 3} {σ : Spins 3} (h : coefficient c hq τ k σ ≠ 0) :
    σ = (fun _ => sc) ∧
      ‖c.length • ∑ i, k i‖ < C * (scale q)^(-1+τ:ℝ) ∧
      ∀ i, frequency c (k i) ∈ markerWindow q := by
  let d := profileConstants c hq
  let a := referenceScale q
  let ρ := referenceRadius q τ
  have ha : 0 < a := by dsimp [a, referenceScale]; positivity
  have hρ : 0 < ρ := Real.rpow_pos_of_pos ha _
  let p := oneDateMarkerChart (d.length • k)
  have hs : σ = fun _ => sc := by
    by_contra hn
    have hn' : σ ≠ vacancyScalarSpin 3 := hn
    exact h (by simp only [coefficient, physical, vacancyScalarSector, ite_eq_right hn'])
  have hwave : oneDateMarkerWave a (flatEnvelope ρ) (d.length • k) ≠ 0 := by
    intro hz
    exact h (by simp [coefficient, physical, vacancyScalarSector, hs,
      scalar, show oneDateMarkerWave (referenceScale q) (flatEnvelope (referenceRadius q τ))
        ((profileConstants c hq).length • k) = 0 from hz])
  change flatEnvelope ρ p.1 * oneDateMarkerRelative a p.1 p.2 ≠ 0 at hwave
  have hη : flatEnvelope ρ p.1 ≠ 0 := fun hz => hwave (by rw [hz, zero_mul])
  have hR : oneDateMarkerRelative a p.1 p.2 ≠ 0 := fun hz => hwave (by rw [hz, mul_zero])
  have hOld : oneDateMarkerEnvelope ρ p.1 ≠ 0 := by
    unfold oneDateMarkerEnvelope
    exact div_ne_zero ((momentumBump_pos_iff hρ p.1).2 (flatEnvelope_radius hρ hη)).ne'
      (Real.sqrt_pos.mpr (oneDateMarkerBumpMass_pos hρ)).ne'
  apply PhysicalCopyTrueMarker.coefficient_support c hq hτ hC hw
  unfold PhysicalCopyTrueMarker.coefficient oneDateMarkerPhysical
  rw [ite_eq_left hs]
  change ((Real.sqrt (markerJacobian d) * (oneDateMarkerEnvelope ρ p.1 *
    oneDateMarkerRelative a p.1 p.2) : ℝ) : ℂ) ≠ 0
  exact mod_cast mul_ne_zero (Real.sqrt_pos.mpr (markerJacobian_pos d)).ne' (mul_ne_zero hOld hR)

private theorem scalar_square (c : Constants) (a ρ : ℝ) (k : Shell 3) :
    scalar c a ρ k ^ 2 =
      markerJacobian c * oneDateMarkerWave a (flatEnvelope ρ) (c.length • k) ^ 2 := by
  rw [scalar, mul_pow, Real.sq_sqrt (markerJacobian_pos c).le]

private theorem scalar_unit (c : Constants) {a ρ : ℝ} (ha : 0 < a) (hρ : 0 < ρ)
    (hw : ρ ≤ (20 * a ^ (3 / 4 : ℝ))⁻¹) :
    Integrable (fun k => scalar c a ρ k ^ 2) ∧ (∫ k, scalar c a ρ k ^ 2) = 1 := by
  have h := flatWave_unit ha hρ hw
  have hc := markerLength_pos c
  simp only [scalar_square]
  refine ⟨(h.1.comp_smul hc.ne').const_mul _, ?_⟩
  rw [integral_const_mul, Measure.integral_comp_smul_of_nonneg volume
    (fun k => oneDateMarkerWave a (flatEnvelope ρ) k ^ 2) c.length (hR := hc.le),
    smul_eq_mul, h.2, mul_one]
  exact mul_inv_cancel₀ (markerJacobian_pos c).ne'

theorem coefficient_rotation (c : Constants) {q : ℕ} (hq : 0 < q) (τ : ℝ)
    (k : Shell 3) (σ : Spins 3) (R : Space3 ≃ₗᵢ[ℝ] Space3) :
    coefficient c hq τ (R ∘ k) σ = coefficient c hq τ k σ := by
  unfold coefficient physical vacancyScalarSector
  congr 1
  unfold scalar
  have hR : ((profileConstants c hq).length • (R ∘ k) : Shell 3) =
      R ∘ ((profileConstants c hq).length • k : Shell 3) := by
    funext i
    exact (R.map_smul _ _).symm
  simp only [hR, oneDateMarkerWave_rotation _ _ (fun _ _ he => flatEnvelope_radial _ he)]

theorem exists_marker {c : Constants} (x : Realized c) {q : ℕ} (hq : 0 < q) {τ : ℝ}
    (hw : referenceRadius q τ ≤ (20 * referenceScale q ^ (3 / 4 : ℝ))⁻¹) :
    ∃ v : x.H.E, ‖v‖ = 1 ∧ (x.F.wave 3 v =ᵐ[volume] coefficient c hq τ) ∧
      ∀ n, n ≠ 3 → x.F.wave n v =ᵐ[volume] 0 := by
  let d := profileConstants c hq
  let a := referenceScale q
  let ρ := referenceRadius q τ
  have ha : 0 < a := by dsimp [a, referenceScale]; positivity
  have hρ : 0 < ρ := Real.rpow_pos_of_pos ha _
  obtain ⟨hInt, hUnit⟩ := scalar_unit d ha hρ hw
  let f (k : Shell 3) : ℂ := scalar d a ρ k
  have hf : MemLp f 2 volume := by
    have hC := oneDateMarkerChart.measurable.comp (measurable_const_smul d.length)
    have hScalar : Measurable (scalar d a ρ) := by
      unfold scalar oneDateMarkerWave
      exact (((flatEnvelope_smooth ρ).continuous.measurable.comp (measurable_fst.comp hC)).mul
        ((markerRelativeMeasurable a).comp hC)).const_mul _
    have hMeas : Measurable f := Complex.continuous_ofReal.measurable.comp hScalar
    apply (memLp_two_iff_integrable_sq_norm hMeas.aestronglyMeasurable).2
    simpa only [f, Complex.norm_real, Real.norm_eq_abs, sq_abs] using hInt
  have hPerm (π : Equiv.Perm (Fin 3)) (k : Shell 3) : f (k ∘ π) = f k := by
    unfold f scalar
    change ((Real.sqrt (markerJacobian d) *
      oneDateMarkerWave a (flatEnvelope ρ) ((d.length • k) ∘ π) : ℝ) : ℂ) = _
    rw [oneDateMarkerWave_perm a (flatEnvelope ρ) (d.length • k) π]
  obtain ⟨v, hV, hOff⟩ := vacancyFock_singleSector x.F (vacancyScalarSector_valid hf hPerm)
  have hN := vacancyFock_pairing x.F hV hV hOff
  have hR := congrArg Complex.re hN
  rw [QG.Scalar.Scattering.sectorInner_diag_re] at hR
  have hPoint (k : Shell 3) : (∑ σ, ‖vacancyScalarSector f k σ‖ ^ 2) = scalar d a ρ k ^ 2 := by
    rw [Finset.sum_eq_single (vacancyScalarSpin 3)]
    · simp [vacancyScalarSector, f, Complex.norm_real, sq_abs]
    · intro σ _ hσ
      simp [vacancyScalarSector, hσ]
    · simp
  have hNormSq : ‖v‖ ^ 2 = 1 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ)]
    change (⟪v, v⟫_ℂ).re = _
    rw [hR]
    simp_rw [hPoint]
    exact hUnit
  exact ⟨v, (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (hNormSq.trans (one_pow 2).symm), hV, hOff⟩

end QG.Scalar.Microscopic.FlatMarkerPhysical
