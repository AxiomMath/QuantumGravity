import QG.Scalar.Geometry.Normalization.Vacuum

/-! The ordinary-amplitude image of the Hamiltonian speed is bounded
on the order-two phase space, including at zero frequency. -/

noncomputable section
open Filter MeasureTheory
open scoped ENNReal

namespace QG.Scalar.Fields
open ScalarModel Canonical.BH.RegularFlow Boson
open QG.Scalar.Geometry

private theorem sqrt_norm_le_weight (k : Space3) : Real.sqrt ‖k‖ ≤ bracket k ^ 2 := by
  have hk := norm_nonneg k
  rw [bracket, Real.sq_sqrt (by positivity)]
  have hh : 0 ≤ 1 + ‖k‖ ^ 2 := by positivity
  apply (Real.sqrt_le_iff).mpr
  refine ⟨hh, ?_⟩
  nlinarith [sq_nonneg (‖k‖ - 1), sq_nonneg (‖k‖ ^ 2)]

private theorem infrared_scale_eq (c : Constants) (k : Space3) :
    (Real.sqrt (c.hbar * ‖k‖))⁻¹ * ‖k‖ =
      (Real.sqrt c.hbar)⁻¹ * Real.sqrt ‖k‖ := by
  rw [Real.sqrt_mul c.quantum.le, mul_inv_rev, mul_comm (Real.sqrt ‖k‖)⁻¹,
    mul_assoc]
  congr 1
  by_cases h : ‖k‖ = 0
  · simp [h]
  have hs : Real.sqrt ‖k‖ ≠ 0 := (Real.sqrt_pos.mpr (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h))).ne'
  calc
    _ = (Real.sqrt ‖k‖)⁻¹ * Real.sqrt ‖k‖ ^ 2 :=
      congrArg ((Real.sqrt ‖k‖)⁻¹ * ·) (Real.sq_sqrt (norm_nonneg k)).symm
    _ = _ := by rw [pow_two, ← mul_assoc, inv_mul_cancel₀ hs, one_mul]

private def generatorSymbol (c : Constants) (k : Space3) : ℂ :=
  -Complex.I * ((Real.sqrt c.hbar)⁻¹ * Real.sqrt ‖k‖ / bracket k ^ 2 : ℝ)

private theorem generatorSymbol_bound (c : Constants) (k : Space3) :
    ‖generatorSymbol c k‖ ≤ (Real.sqrt c.hbar)⁻¹ := by
  have hb : 0 < bracket k ^ 2 := by unfold bracket; positivity
  rw [generatorSymbol, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity), mul_div_assoc]
  exact mul_le_of_le_one_right (by positivity)
    ((div_le_one hb).mpr (sqrt_norm_le_weight k))

private def generatorSymbolLp (c : Constants) : Lp ℂ ∞ (volume : Measure Space3) :=
  (memLp_top_of_bound (show AEStronglyMeasurable (generatorSymbol c) volume by
    apply Measurable.aestronglyMeasurable
    unfold generatorSymbol bracket
    fun_prop) _ (.of_forall (generatorSymbol_bound c))).toLp _

/-- Multiply by the canonical Hamiltonian speed and convert to ordinary
amplitude coordinates in one bounded operation. -/
def infraredGenerator (c : Constants) : Phase →L[ℝ] Phase :=
  let M := (((ContinuousLinearMap.mul ℂ ℂ).holderL volume ∞ 2 2)
    (generatorSymbolLp c)).restrictScalars ℝ
  ContinuousLinearMap.pi (fun i : Component => M ∘L ContinuousLinearMap.proj i)

private theorem generator_ae (c : Constants) (p : Phase) (i : Component) :
    ⇑(infraredGenerator c p i) =ᵐ[volume] fun k => generatorSymbol c k * p i k := by
  have h : ⇑(generatorSymbolLp c) =ᵐ[volume] generatorSymbol c := by
    unfold generatorSymbolLp
    exact MemLp.coeFn_toLp _
  exact ((ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (generatorSymbolLp c) (p i)).trans
    (h.mono fun k hk => by
      change generatorSymbolLp c k * p i k = _
      rw [hk])

private theorem generator_point (c : Constants) (y : Amp) (i : Component) (k : Space3) :
    generatorSymbol c k * xWeight 2 y k i = toAmp c (vectorField y) k i := by
  have hb : 0 < bracket k ^ 2 := by unfold bracket; positivity
  simp only [generatorSymbol, xWeight, weightedAmp, toAmp, vectorField, Pi.smul_apply,
    Complex.real_smul]
  rw [← infrared_scale_eq]
  push_cast
  have he : (↑(bracket k) : ℂ) ^ 2 ≠ 0 := by
    exact_mod_cast hb.ne'
  have hbr : (↑(bracket k) : ℂ) ≠ 0 := by
    intro hz
    exact he (by simp [hz])
  field_simp [hbr]

/-- The integrated speed enjoys ordinary-amplitude admissibility all the
way to the zero-frequency endpoint. -/
theorem infraredGenerator_apply {c : Constants} {y : Amp} (hy : X 2 y) :
    Amplitude (toAmp c (vectorField y)) ∧
      coordinates 0 (toAmp c (vectorField y)) = infraredGenerator c (coordinates 2 y) := by
  let z := toAmp c (vectorField y)
  have hw : xWeight 0 z = z := by
    funext k
    simp [xWeight, weightedAmp]
  have hrep (i : Component) : ⇑(infraredGenerator c (coordinates 2 y) i) =ᵐ[volume] fun k => z k i := by
    have h (i : Component) : ⇑(coordinates 2 y i) =ᵐ[volume] fun k => xWeight 2 y k i := by
      rw [coordinates, dite_eq_left (hy.1 i)]
      exact (hy.1 i).coeFn_toLp
    filter_upwards [generator_ae c (coordinates 2 y) i, h i] with k hk hl
    rw [hk, hl, generator_point]
  have hz : Amplitude z := by
    refine ⟨fun i => (Lp.memLp _).ae_eq (hrep i), ?_⟩
    filter_upwards [hy.2] with k hk
    have he : z k = generatorSymbol c k • xWeight 2 y k := funext fun i => (generator_point c y i k).symm
    rw [he]
    exact screen_smul _ hk
  refine ⟨hz, funext fun i => Lp.ext ?_⟩
  rw [coordinates, hw, dite_eq_left (hz.1 i)]
  exact ((hz.1 i).coeFn_toLp).trans (hrep i).symm

theorem infraredGenerator_opNorm (c : Constants) :
    ‖infraredGenerator c‖ ≤ (Real.sqrt c.hbar)⁻¹ := by
  let M := (Real.sqrt c.hbar)⁻¹
  have hM : 0 ≤ M := by dsimp [M]; positivity
  refine ContinuousLinearMap.opNorm_le_bound _ hM fun p => ?_
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hM (norm_nonneg _))).mpr fun i => ?_
  refine (Lp.norm_le_mul_norm_of_ae_le_mul (f := infraredGenerator c p i) (g := p i) ?_).trans
    (mul_le_mul_of_nonneg_left (norm_le_pi_norm p i) hM)
  filter_upwards [generator_ae c p i] with k hk
  rw [hk, norm_mul]
  exact mul_le_mul_of_nonneg_right (generatorSymbol_bound c k) (norm_nonneg _)

end QG.Scalar.Fields
