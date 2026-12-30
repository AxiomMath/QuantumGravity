import QG.Scalar.Geometry.Radial.Mesh.RadialMeshSmoothCoordinates
import QG.Scalar.Geometry.Radial.Evolution.RadialQuantifiedWidth

/-! Band-limited moments in the original weighted mesh coordinates. -/

noncomputable section

open Function MeasureTheory Set
open scoped ENNReal NNReal

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH QG.Canonical.BH.FractionSymbol QG.Scalar.Geometry
open private meshWeight from QG.Scalar.Geometry.Radial.Mesh.RadialMeshSmoothCoordinates
open private taper_interval from QG.Scalar.Geometry.Radial.Evolution.RadialQuantifiedWidth

variable {s : Schedule} {j : ℕ}

/-- A fixed compact interval of dilations gives one scalar Fourier
Lebesgue `L²` bound under dilation. The estimate includes the spatial
Jacobian and is valid for arbitrary complex inputs in `L²`. -/
private theorem scheduledTube_compact_dilation_lp {f : Space3 → ℂ} (hf : MemLp f 2 volume)
    {D : ℝ} (hD : D ∈ Icc (1 / 4 : ℝ) 4) :
    MemLp (fun k => f (D • k)) 2 volume ∧
      lpNorm (fun k => f (D • k)) 2 volume ≤ 64 * lpNorm f 2 volume := by
  have hD₀ : 0 < D := (by norm_num : (0 : ℝ) < 1 / 4).trans_le hD.1
  let T (k : Space3) := D • k
  let c : ℝ≥0 := Real.toNNReal ((D ^ (3 : ℕ))⁻¹)
  have hC : (c : ℝ) = (D ^ (3 : ℕ))⁻¹ := Real.coe_toNNReal _ (by positivity)
  have hMap : Measure.map T volume = c • volume := by
    have hDim : Module.finrank ℝ Space3 = 3 := by simp [Space3]
    rw [show T = (D • ·) from rfl, Measure.map_addHaar_smul volume hD₀.ne', hDim,
      abs_of_nonneg (by positivity)]
    rfl
  have hMapMem : MemLp f 2 (Measure.map T volume) := by
    rw [hMap]
    exact hf.smul_measure ENNReal.coe_ne_top
  have hm := (Homeomorph.smulOfNeZero (α := Space3) D hD₀.ne').measurableEmbedding
  have hMeas : Measurable T := hm.measurable
  refine ⟨hm.memLp_map_measure_iff.mp hMapMem, ?_⟩
  have hPow : (c : ℝ) ≤ 64 := by
    rw [hC, ← inv_pow]
    have hInv : D⁻¹ ≤ 4 := by
      exact (inv_le_iff_one_le_mul₀ hD₀).2 (by linarith [hD.1])
    calc
      _ ≤ (4 : ℝ) ^ (3 : ℕ) := pow_le_pow_left₀ (by positivity) hInv _
      _ = 64 := by norm_num
  have hNorm : lpNorm (f ∘ T) 2 volume = lpNorm f 2 (Measure.map T volume) := by
    exact congrArg ENNReal.toReal (eLpNorm_map_measure hMapMem.aestronglyMeasurable hMeas.aemeasurable).symm
  rw [show (fun k => f (D • k)) = f ∘ T from rfl, hNorm, hMap,
    lpNorm_smul_measure_of_ne_top (by norm_num) c]
  change (c : ℝ) ^ ((2 : ℝ≥0∞).toReal)⁻¹ * lpNorm f 2 volume ≤ _
  apply mul_le_mul_of_nonneg_right _ lpNorm_nonneg
  have hExp : ((2 : ℝ≥0∞).toReal)⁻¹ = (1 / 2 : ℝ) := by norm_num
  rw [hExp, ← Real.sqrt_eq_rpow]
  exact (Real.sqrt_le_sqrt hPow).trans ((Real.sqrt_le_iff).2 (by norm_num))

private theorem scheduledTube_weight_moment_pointwise (S : Stage s j)
    {D : ℝ} (hD : D ∈ Icc (1 / 4 : ℝ) 4) (hb : 1 ≤ s.band j) (m ℓ : ℕ) (k : Space3) :
    ‖‖k‖ ^ ℓ * meshWeight S D m k‖ ≤
      (4 * s.band j) ^ ℓ * ((8 * s.band j) ^ m * (16 * (Real.sqrt units.hbar * s.band j))) := by
  let b := s.band j
  have hb₀ : 0 ≤ b := zero_le_one.trans hb
  have hD₀ : 0 ≤ D := (by norm_num : (0 : ℝ) ≤ 1 / 4).trans hD.1
  have ht := taper_interval S ‖D • k‖
  have hOff : b ≤ ‖D • k‖ → S.taper ‖D • k‖ = 0 := by
    intro hk
    linarith [S.taperStep.2.2.2.2 _ hk]
  by_cases hk : ‖D • k‖ ≤ b
  · have hR : ‖k‖ ≤ 4 * b := by
      rw [norm_smul, Real.norm_of_nonneg hD₀] at hk
      nlinarith only [hk, mul_le_mul_of_nonneg_right hD.1 (norm_nonneg k)]
    have hBr : bracket k ≤ 8 * b := (Real.sqrt_le_iff).2 ⟨by positivity, by
      nlinarith only [pow_le_pow_left₀ (norm_nonneg k) hR 2, pow_le_pow_left₀ (by norm_num) hb 2]⟩
    have hRoot : Real.sqrt ‖D • k‖ ≤ b := (Real.sqrt_le_iff).2 ⟨hb₀, by
      nlinarith only [hk, mul_le_mul_of_nonneg_right hb hb₀]⟩
    have hBr₀ : 0 ≤ bracket k := Real.sqrt_nonneg _
    have hNorm₀ : 0 ≤ ‖k‖ ^ ℓ * meshWeight S D m k := by
      unfold meshWeight
      exact mul_nonneg (by positivity) (mul_nonneg (pow_nonneg hBr₀ m)
        (mul_nonneg (sq_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) ht.1)))
    have hD₂ : D ^ 2 ≤ 16 := (pow_le_pow_left₀ hD₀ hD.2 2).trans_eq (by norm_num)
    have hRootT : Real.sqrt units.hbar * Real.sqrt ‖D • k‖ * S.taper ‖D • k‖ ≤
        Real.sqrt units.hbar * b * 1 :=
      mul_le_mul (mul_le_mul_of_nonneg_left hRoot (Real.sqrt_nonneg _)) ht.2 ht.1 (by positivity)
    rw [Real.norm_of_nonneg hNorm₀, meshWeight, Real.sqrt_mul units.quantum.le]
    calc
      _ ≤ (4 * b) ^ ℓ * ((8 * b) ^ m * (16 * ((Real.sqrt units.hbar * b) * 1))) := by
        exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg k) hR _)
          (mul_le_mul (pow_le_pow_left₀ hBr₀ hBr _)
            (mul_le_mul hD₂ hRootT (mul_nonneg (by positivity) ht.1) (by norm_num))
            (mul_nonneg (by positivity) (mul_nonneg (by positivity) ht.1)) (by positivity))
          (mul_nonneg (pow_nonneg hBr₀ _) (mul_nonneg (by positivity) (mul_nonneg (by positivity) ht.1)))
          (by positivity)
      _ = _ := by rw [mul_one]
  · simp only [meshWeight, hOff (le_of_not_ge hk), mul_zero, norm_zero]
    positivity

/-- Moments of the tapered physical scalar amplitude are controlled by
its ordinary scalar Lebesgue `L²` norm, with explicit powers of the
original bandwidth. This applies to the base chart spectrum and each
mesh direction. -/
theorem regularHeatScheduledTube_weightedCoordinateMoment (S : Stage s j)
    {D : ℝ} (hD : D ∈ Icc (1 / 4 : ℝ) 4) (hb : 1 ≤ s.band j)
    (m ℓ : ℕ) {f : Space3 → ℂ} (hf : MemLp f 2 volume) :
    let w := fun k => meshWeight S D m k • f (D • k)
    MemLp (QG.Scalar.Geometry.moment ℓ w) 2 volume ∧
      lpNorm (QG.Scalar.Geometry.moment ℓ w) 2 volume ≤
        (1024 * Real.sqrt units.hbar) * (8 * s.band j) ^ m *
          (4 * s.band j) ^ ℓ * s.band j * lpNorm f 2 volume := by
  intro w
  let C := (4 * s.band j) ^ ℓ * ((8 * s.band j) ^ m * (16 * (Real.sqrt units.hbar * s.band j)))
  let g (k : Space3) := f (D • k)
  let u (k : Space3) := ‖k‖ ^ ℓ * meshWeight S D m k
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have ht : Continuous S.taper := by
    have h : Continuous (fun x => (1 : ℝ) - (1 - S.taper x)) :=
      continuous_const.sub (S.taperStep.2.1 0).continuous
    simpa only [sub_sub_cancel] using h
  have hu : Continuous u := by
    dsimp [u, meshWeight, bracket]
    fun_prop
  have hEq : QG.Scalar.Geometry.moment ℓ w = u • g := by
    funext k
    exact smul_smul _ _ _
  obtain ⟨hg, hPrice⟩ := scheduledTube_compact_dilation_lp hf hD
  have hPt (k : Space3) := scheduledTube_weight_moment_pointwise S hD hb m ℓ k
  have hU : MemLp u ∞ volume := memLp_top_of_bound hu.aestronglyMeasurable C (.of_forall hPt)
  rw [hEq]
  refine ⟨hU.smul hg, (lpNorm_mono_real (hg.norm.const_mul C) (fun k => ?_)).trans ?_⟩
  · change ‖u k • g k‖ ≤ C * ‖g k‖
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (hPt k) (norm_nonneg (g k))
  · rw [show (fun k => C * ‖g k‖) = C • (fun k => ‖g k‖) from rfl,
      lpNorm_const_smul, coe_nnnorm, Real.norm_of_nonneg hC, lpNorm_norm hg.aestronglyMeasurable]
    exact (mul_le_mul_of_nonneg_left hPrice hC).trans_eq (by dsimp [C]; ring)

end QG.Scalar.Fields
