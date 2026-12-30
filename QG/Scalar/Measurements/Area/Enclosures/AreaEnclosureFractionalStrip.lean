import Mathlib.Analysis.Complex.Norm
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod

/-! The exterior-strip bound for the zero-extension fractional form. -/

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace QG.Scalar.Laboratory

variable {E : Type*} [NormedAddCommGroup E]

/-- The unnormalized zero-extension fractional quadratic form from Volume III. -/
def areaEnclosureFractionalEnergy (q : ℝ → E) : ℝ≥0∞ :=
  ∫⁻ z : ℝ × ℝ, ENNReal.ofReal (‖q z.1 - q z.2‖^2 / (z.1-z.2)^2)
    ∂(volume.prod volume)

/-- Comparing the original kernel with its lower bound on one exterior
strip needs no extension across a boundary. The exterior strip [b+1,b+2]
has length one, and the estimate is uniform in the angular value space. -/
theorem areaEnclosureFractionalStrip_lintegral {a b : ℝ} (hab : a ≤ b)
    {q : ℝ → E} (hq : StronglyMeasurable q)
    (hOutside : ∀ y ∈ Icc (b+1) (b+2), q y = 0) :
    (∫⁻ x in Icc a b, ENNReal.ofReal (‖q x‖^2)) ≤
      ENNReal.ofReal ((b+2-a)^2) * areaEnclosureFractionalEnergy q := by
  let D := b+2-a
  have hD : 0 < D := by unfold D; linarith
  let K := fun (x y : ℝ) => ENNReal.ofReal (‖q x-q y‖^2/(x-y)^2)
  have hKm : Measurable (fun z : ℝ × ℝ => K z.1 z.2) := by
    exact (((((hq.comp_measurable measurable_fst).sub
      (hq.comp_measurable measurable_snd)).norm.measurable).pow_const 2).div
      ((measurable_fst.sub measurable_snd).pow_const 2)).ennreal_ofReal
  have hTonelli : areaEnclosureFractionalEnergy q = ∫⁻ x, ∫⁻ y, K x y := by
    exact lintegral_prod _ hKm.aemeasurable
  have hLower (x : ℝ) (hx : x ∈ Icc a b) :
      ENNReal.ofReal (‖q x‖^2) ≤ ENNReal.ofReal (D^2)*(∫⁻ y, K x y) := by
    have hStrip :
        ENNReal.ofReal (‖q x‖^2/D^2) ≤ ∫⁻ y in Icc (b+1) (b+2), K x y := by
      rw [← mul_one (ENNReal.ofReal (‖q x‖^2/D^2))]
      have hLen : volume (Icc (b+1) (b+2)) = 1 := by
        rw [Real.volume_Icc, show b+2-(b+1) = 1 by ring, ENNReal.ofReal_one]
      rw [← hLen, ← setLIntegral_const]
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
      have hxy : x < y := lt_of_le_of_lt hx.2 (by linarith [hy.1])
      have hDist : |x-y| ≤ D := by
        rw [abs_of_neg (sub_neg.mpr hxy)]
        unfold D
        linarith [hx.1, hy.2]
      have hDen : (x-y)^2 ≤ D^2 := by
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hDist 2
      have hDen₀ : 0 < (x-y)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hxy.ne)
      apply ENNReal.ofReal_le_ofReal
      rw [hOutside _ hy, sub_zero]
      exact div_le_div_of_nonneg_left (sq_nonneg _) hDen₀ hDen
    have hAll : ENNReal.ofReal (‖q x‖^2/D^2) ≤ ∫⁻ y, K x y :=
      hStrip.trans (lintegral_mono' Measure.restrict_le_self le_rfl)
    calc
      _ = ENNReal.ofReal (D^2) * ENNReal.ofReal (‖q x‖^2/D^2) := by
        rw [← ENNReal.ofReal_mul (sq_nonneg D), mul_comm, div_mul_cancel₀ _ (pow_ne_zero _ hD.ne')]
      _ ≤ _ := by gcongr
  rw [hTonelli]
  calc
    _ ≤ ∫⁻ x in Icc a b, ENNReal.ofReal (D^2) * ∫⁻ y, K x y := by
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
      exact hLower x hx
    _ = ENNReal.ofReal (D^2) * (∫⁻ x in Icc a b, ∫⁻ y, K x y) :=
      lintegral_const_mul _ hKm.lintegral_prod_right
    _ ≤ _ := by
      gcongr
      exact Measure.restrict_le_self

/-- For a compact interval profile the strip supplies both the L² class and
the quantitative bound. The parameter A is the square-root budget for the
unnormalized fractional energy. -/
theorem areaEnclosureFractionalStrip_L2 {a b A : ℝ} (hab : a ≤ b) (hA : 0 ≤ A)
    {q : ℝ → E} (hq : StronglyMeasurable q)
    (hOutside : ∀ y ∈ Icc (b+1) (b+2), q y = 0)
    (hEnergy : areaEnclosureFractionalEnergy q ≤ ENNReal.ofReal (A^2)) :
    MemLp q 2 (volume.restrict (Icc a b)) ∧
    Real.sqrt (∫ x in Icc a b, ‖q x‖^2) ≤ (b+2-a)*A := by
  let μ := (volume : Measure ℝ).restrict (Icc a b)
  let D := b+2-a
  have hD : 0 ≤ D := by unfold D; linarith
  have hBound : (∫⁻ x, ENNReal.ofReal (‖q x‖^2) ∂μ) ≤ ENNReal.ofReal ((D*A)^2) := by
    calc
      _ ≤ ENNReal.ofReal (D^2) * areaEnclosureFractionalEnergy q :=
        areaEnclosureFractionalStrip_lintegral hab hq hOutside
      _ ≤ ENNReal.ofReal (D^2) * ENNReal.ofReal (A^2) := by gcongr
      _ = _ := by rw [← ENNReal.ofReal_mul (sq_nonneg _), mul_pow]
  have hn : 0 ≤ᵐ[μ] (fun x => ‖q x‖^2) := ae_of_all _ fun _ => sq_nonneg _
  have hi : Integrable (fun x => ‖q x‖^2) μ :=
    ⟨(hq.norm.measurable.pow_const 2).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal hn).mpr (hBound.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨(memLp_two_iff_integrable_sq_norm hq.aestronglyMeasurable).mpr hi, ?_⟩
  have hs : (∫ x : ℝ, ‖q x‖^2 ∂μ) ≤ (D*A)^2 := by
    rw [← ofReal_integral_eq_lintegral_ofReal hi hn] at hBound
    exact (ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).mp hBound
  simpa only [Real.sqrt_sq (mul_nonneg hD hA)] using Real.sqrt_le_sqrt hs

/-- Applying the strip estimate to the two real profiles in f+ig gives
the L² supplier with M=‖f‖+‖g‖. The square-root energy factor is allowed
to include the physical normalization √(2πℏ). -/
theorem areaEnclosureFractionalPair_L2 [NormedSpace ℂ E]
    {a b k Mf Mg : ℝ} (hab : a ≤ b) (hk : 0 ≤ k) (hMf : 0 ≤ Mf) (hMg : 0 ≤ Mg)
    {qf qg : ℝ → E} (hqf : StronglyMeasurable qf) (hqg : StronglyMeasurable qg)
    (hOutf : ∀ y ∈ Icc (b+1) (b+2), qf y = 0)
    (hOutg : ∀ y ∈ Icc (b+1) (b+2), qg y = 0)
    (hEnerf : areaEnclosureFractionalEnergy qf ≤ ENNReal.ofReal ((k*Mf)^2))
    (hEnerg : areaEnclosureFractionalEnergy qg ≤ ENNReal.ofReal ((k*Mg)^2)) :
    let q := fun x => qf x + Complex.I • qg x
    MemLp q 2 (volume.restrict (Icc a b)) ∧
      Real.sqrt (∫ x in Icc a b, ‖q x‖^2) ≤ ((b+2-a)*k)*(Mf+Mg) := by
  intro q
  let μ := (volume : Measure ℝ).restrict (Icc a b)
  obtain ⟨hf, hfB⟩ := areaEnclosureFractionalStrip_L2 hab (mul_nonneg hk hMf) hqf hOutf hEnerf
  obtain ⟨hg, hgB⟩ := areaEnclosureFractionalStrip_L2 hab (mul_nonneg hk hMg) hqg hOutg hEnerg
  have hs : MemLp (Complex.I • qg) 2 μ := hg.const_smul Complex.I
  have hq : MemLp q 2 μ := hf.add hs
  have hNorm {φ : ℝ → E} (hφ : MemLp φ 2 μ) :
      lpNorm φ 2 μ = Real.sqrt (∫ x, ‖φ x‖^2 ∂μ) := by
    rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by simp) hφ.aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.sqrt_eq_rpow, one_div]
  refine ⟨hq, ?_⟩
  have hTri := lpNorm_add_le (g := Complex.I • qg) hf (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  change lpNorm q 2 μ ≤ lpNorm qf 2 μ + lpNorm (Complex.I • qg) 2 μ at hTri
  rw [lpNorm_const_smul, Complex.nnnorm_I, NNReal.coe_one, one_mul, hNorm hq, hNorm hf, hNorm hg] at hTri
  calc
    _ ≤ _ := hTri
    _ ≤ (b+2-a)*(k*Mf) + (b+2-a)*(k*Mg) := add_le_add hfB hgB
    _ = _ := by ring

end QG.Scalar.Laboratory
