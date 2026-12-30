import QG.Scalar.Geometry.Dirichlet.PerturbPointwise
import QG.Scalar.Geometry.Dirichlet.PerturbMixed

/-! Spatial multiplier bounds for the exact nearby Hessian difference. -/

noncomputable section
open Filter Matrix Set MeasureTheory
open scoped Topology ENNReal NNReal

namespace QG.Scalar.Geometry
open QG.ScalarModel QG.Geometry QG.Geometry.Hamiltonian QG.Canonical

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1500000

def fieldHessianDifference (c : Constants) (V₀ : ValueCoordinates)
    (V : Space3 → ValueCoordinates) (D : Space3 → RateCoordinates) : AuxiliaryKernel :=
  fun i j x => fieldHessianCoefficient c (V x,D x) (i,j) -
    fieldHessianCoefficient c (V₀,0) (i,j)

private theorem norm_le_of_continuous_bound {p : ℝ≥0∞} {f g : Function3}
    (hf : Continuous f) (hg : MemLp g p volume) (h : ∀ x, ‖f x‖ ≤ g x) :
    MemLp f p volume ∧ lpNorm f p volume ≤ lpNorm g p volume := by
  refine ⟨hg.mono' hf.aestronglyMeasurable (.of_forall h), ?_⟩
  simp only [← toReal_eLpNorm]
  exact ENNReal.toReal_mono hg.eLpNorm_ne_top
    (eLpNorm_mono_ae hf.aestronglyMeasurable (.of_forall fun x => (h x).trans (le_abs_self _)))

private theorem norm_le_of_continuous_uniform {f : Function3}
    (hf : Continuous f) {ε : ℝ} (h : ∀ x, ‖f x‖ ≤ ε) :
    MemLp f ∞ volume ∧ lpNorm f ∞ volume ≤ ε := by
  have hm : MemLp f ∞ volume := memLp_top_of_bound hf.aestronglyMeasurable ε (.of_forall h)
  refine ⟨hm, ?_⟩
  rw [← toReal_eLpNorm, eLpNorm_exponent_top hm.aestronglyMeasurable]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (eLpNormEssSup_le_of_ae_bound (μ := volume) (.of_forall h))).trans_eq
      (ENNReal.toReal_ofReal ((norm_nonneg _).trans (h 0)))

private theorem field_holder_three_three : ENNReal.HolderTriple 3 3 (3/2) := by
  have hp (p q r : ℝ≥0) (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0)
      (h : (p : ℝ)⁻¹ + (q : ℝ)⁻¹ = (r : ℝ)⁻¹) :
      ENNReal.HolderTriple (p : ℝ≥0∞) (q : ℝ≥0∞) (r : ℝ≥0∞) := by
    constructor
    rw [← ENNReal.coe_inv hp, ← ENNReal.coe_inv hq, ← ENNReal.coe_inv hr, ← ENNReal.coe_add,
      ENNReal.coe_inj]
    exact_mod_cast h
  simpa only [ENNReal.coe_div (by norm_num : (2 : ℝ≥0) ≠ 0), ENNReal.coe_ofNat] using
    hp 3 3 (3/2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem lpNorm_real_const_mul {f : Function3} {p : ℝ≥0∞} {C : ℝ} (hC : 0 ≤ C) :
    lpNorm (fun x => C * f x) p volume = C * lpNorm f p volume := by
  simpa only [Pi.smul_def, smul_eq_mul, coe_nnnorm, Real.norm_eq_abs, abs_of_nonneg hC] using
    lpNorm_const_smul C f volume (p := p)

/-- The Hessian difference satisfies the three exact multiplier estimates
once the value coordinates are uniformly near their reference and the
rate coordinates have sufficiently small spatial L³ norm. -/
theorem fieldHessianDifference_small (c : Constants) (V₀ : ValueCoordinates)
    (h₀ : 0 < (DensityValues.ofCoords V₀).metric.det) {ε : ℝ} (hε : 0 < ε) :
    ∃ r > 0, ∃ q > 0, ∀ (V : Space3 → ValueCoordinates) (D : Space3 → RateCoordinates),
      Continuous V → Continuous D → (∀ x, dist (V x) V₀ ≤ r) →
      MemLp D 3 volume → lpNorm D 3 volume ≤ q →
      AuxiliaryKernelBound (fieldHessianDifference c V₀ V D) ε := by
  obtain ⟨r,hr,C,hC,hpos,hpt⟩ := fieldHessianCoefficient_near c V₀ h₀ hε
  let q := min 1 (ε / C)
  have hq : 0 < q := lt_min zero_lt_one (div_pos hε hC)
  refine ⟨r,hr,q,hq,fun V D hV hD hv hDL hDn i j => ?_⟩
  have hδ₁ : lpNorm D 3 volume ≤ 1 := hDn.trans (min_le_left _ _)
  have hδ₂ : C * lpNorm D 3 volume ≤ ε :=
    mul_comm (lpNorm D 3 volume) C ▸ (le_div_iff₀ hC).mp (hDn.trans (min_le_right _ _))
  have hδ₃ : C * lpNorm D 3 volume ^ 2 ≤ ε :=
    (mul_le_mul_of_nonneg_left (pow_two (lpNorm D 3 volume) ▸
      mul_le_of_le_one_right lpNorm_nonneg hδ₁) hC.le).trans hδ₂
  have hcont : ∀ i j, Continuous (fieldHessianDifference c V₀ V D i j) := by
    intro i j
    apply continuous_iff_continuousAt.mpr
    intro x
    have hp := densityJetCoefficient_continuousAt_coords c (V x,D x) (hpos (V x) (hv x)) i j
    exact (hp.comp_of_eq ((hV.prodMk hD).continuousAt (x := x)) rfl).sub continuousAt_const
  let g : Function3 := fun x => ‖D x‖
  have hg : MemLp g 3 volume := hDL.norm
  have hgn : lpNorm g 3 volume = lpNorm D 3 volume := lpNorm_norm hDL.aestronglyMeasurable 3
  have hscalar (i j : AuxiliaryJet) (h : ∀ x, ‖fieldHessianDifference c V₀ V D i j x‖ ≤ C * ‖D x‖) :
      MemLp (fieldHessianDifference c V₀ V D i j) 3 volume ∧
        lpNorm (fieldHessianDifference c V₀ V D i j) 3 volume ≤ ε := by
    obtain ⟨hm,hn⟩ := norm_le_of_continuous_bound (hcont i j) (hg.const_mul C) h
    rw [lpNorm_real_const_mul hC.le, hgn] at hn
    exact ⟨hm, hn.trans hδ₂⟩
  rcases i with i | i <;> rcases j with j | j
  · let _ := field_holder_three_three
    have hb (x : Space3) : ‖fieldHessianDifference c V₀ V D (.inl i) (.inl j) x‖ ≤ C * (g * g) x := by
      simpa only [fieldHessianDifference, Real.norm_eq_abs, Pi.mul_apply, g, pow_two] using
        hpt (V x) (D x) (hv x) (.inl i) (.inl j)
    obtain ⟨hm,hn⟩ := norm_le_of_continuous_bound (hcont (.inl i) (.inl j))
      ((hg.mul hg : MemLp (g*g) (3/2) volume).const_mul C) hb
    rw [lpNorm_real_const_mul hC.le] at hn
    exact ⟨hm, hn.trans ((mul_le_mul_of_nonneg_left (spatial_lpNorm_mul hg hg) hC.le).trans
      (by simpa only [hgn, pow_two] using hδ₃))⟩
  · apply hscalar
    intro x
    exact hpt (V x) (D x) (hv x) (.inl i) (.inr j)
  · apply hscalar
    intro x
    exact hpt (V x) (D x) (hv x) (.inr i) (.inl j)
  · exact norm_le_of_continuous_uniform (hcont (.inr i) (.inr j))
      (fun x => hpt (V x) (D x) (hv x) (.inr i) (.inr j))

end QG.Scalar.Geometry
