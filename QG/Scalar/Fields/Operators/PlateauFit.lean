import QG.ScalarModel.BlackHoles.RegularEnergy
import QG.Boson.Characteristics
import QG.Scalar.Fields.Occupation.GuardSwitch
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! The Stone spectrum of a bounded self-adjoint fit and its double plateau sandwich. -/

noncomputable section
open MeasureTheory NormedSpace
open scoped ComplexConjugate

namespace QG.Scalar.Fields
open ScalarModel BH Recognition

variable {H : Hilbert}

local instance : NormedAlgebra ℚ (Op H) := NormedAlgebra.restrictScalars ℚ ℂ (Op H)

private def exponentialAction (A : Op H) (t : ℝ) : Op H :=
  exp (t • (Complex.I • A))

private theorem exponentialAction_norm (A : Op H) (ha : IsSelfAdjoint A) (t : ℝ) (v : H.E) :
    ‖exponentialAction A t v‖ = ‖v‖ := by
  have hskew : t • (Complex.I • A) ∈ skewAdjoint (Op H) := by
    rw [skewAdjoint.mem_iff, star_smul, star_smul, ha.star_eq]
    simp [Complex.conj_I]
  have hu := (Unitary.mem_iff.mp (exp_mem_unitary_of_mem_skewAdjoint hskew)).1
  exact ((exponentialAction A t).norm_map_iff_adjoint_comp_self.mpr hu) v

private theorem exponentialAction_add (A : Op H) (s t : ℝ) (v : H.E) :
    exponentialAction A s (exponentialAction A t v) = exponentialAction A (s + t) v := by
  have hcomm := ((Commute.refl (Complex.I • A)).smul_left s).smul_right t
  simp only [exponentialAction, add_smul, exp_add_of_commute hcomm]
  rfl

private theorem exponentialAction_zero (A : Op H) (v : H.E) : exponentialAction A 0 v = v := by
  simp [exponentialAction]

private def exponentialGroup (A : Op H) (ha : IsSelfAdjoint A) (t : ℝ) : Unitary H H :=
  LinearIsometryEquiv.ofSurjective
    { toLinearMap := (exponentialAction A t).toLinearMap
      norm_map' := exponentialAction_norm A ha t }
    (fun v => ⟨exponentialAction A (-t) v, by
      change exponentialAction A t (exponentialAction A (-t) v) = v
      rw [exponentialAction_add, add_neg_cancel, exponentialAction_zero]⟩)

private theorem exponentialGroup_deriv (A : Op H) (ha : IsSelfAdjoint A) (v : H.E) :
    HasDerivAt (fun t => exponentialGroup A ha t v) (Complex.I • A v) 0 := by
  have h := hasDerivAt_exp_smul_const (𝕂 := ℝ) (Complex.I • A) 0
  have he := ((ContinuousLinearMap.apply ℂ H.E v).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt
    (0 : ℝ) h
  simpa [exponentialGroup, exponentialAction, Function.comp_def] using he

/-- Every bounded self-adjoint operator has a spectral resolution with its full graph and
its exponential group in the angular phase convention. -/
theorem boundedSelfAdjointSpectrum (A : Op H) (ha : IsSelfAdjoint A) :
    ∃ D : Spectrum H, D.operator = everywhere A ∧
      ∀ t : ℝ, ∀ v : H.E, D.bounded (fun e => cis (t * e)) v =
        exp (((t : ℂ) * Complex.I) • A) v := by
  have hg (s t : ℝ) (v : H.E) :
      exponentialGroup A ha s (exponentialGroup A ha t v) = exponentialGroup A ha (s + t) v :=
    exponentialAction_add A s t v
  have hc (v : H.E) : Continuous fun t => exponentialGroup A ha t v :=
    (ContinuousLinearMap.apply ℂ H.E v).continuous.comp
      (differentiable_exp_smul_const ℝ (Complex.I • A)).continuous
  obtain ⟨D, hD⟩ := Boson.stone_exists (exponentialGroup A ha) hg hc
  refine ⟨D, ?_, ?_⟩
  · apply graphExt
    intro v w
    rw [everywhereGraph, ← hD.2 v w]
    refine ⟨fun hw => ?_, fun hw => hw ▸ exponentialGroup_deriv A ha v⟩
    exact (smul_right_injective H.E Complex.I_ne_zero)
      ((exponentialGroup_deriv A ha v).unique hw)
  · intro t v
    change D.bounded (fun e => Complex.exp (Complex.I * (t * e : ℝ))) v = _
    rw [← hD.1 t v]
    change exp (t • (Complex.I • A)) v = _
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul]
    rfl

private theorem plateauSymbol_bounds (b : Plateau) (j : ℕ) (scale u : ℝ) :
    0 ≤ 1 - b.taper j (u / scale) ∧ 1 - b.taper j (u / scale) ≤ 1 := by
  obtain ⟨h₀, h₁⟩ := step_bounds (b.smooth j).2 (u / scale)
  exact ⟨sub_nonneg.mpr h₁, sub_le_self _ h₀⟩

/-- The plateau's real spectral multiplier is Borel and bounded by one. -/
theorem plateauWindow_borel (b : Plateau) (j : ℕ) (scale : ℝ) :
    IsBoundedBorel (fun u => (1 - b.taper j (u / scale) : ℝ) : ℝ → ℂ) := by
  have hm : Measurable (b.taper j) := ((b.smooth j).2.2.1 0).continuous.measurable
  refine ⟨(measurable_const.sub (hm.comp (measurable_id.div_const scale))).complex_ofReal, 1,
    fun u => ?_⟩
  obtain ⟨h₀, h₁⟩ := plateauSymbol_bounds b j scale u
  simpa only [Complex.norm_real, Real.norm_of_nonneg h₀] using h₁

/-- Each plateau window is self-adjoint and a positive contraction. -/
theorem plateauWindow_spec (b : Plateau) (D : Spectrum H) (j : ℕ) (scale : ℝ) :
    IsSelfAdjoint (b.window D j scale) ∧ 0 ≤ b.window D j scale ∧
      ‖b.window D j scale‖ ≤ 1 ∧ b.window D j scale ≤ 1 := by
  obtain ⟨hp, hn⟩ := spectral_switch D (plateauWindow_borel b j scale) (plateauSymbol_bounds b j scale)
  exact ⟨IsSelfAdjoint.of_nonneg hp, hp, hn, (CStarAlgebra.norm_le_one_iff_of_nonneg _ hp).mp hn⟩

/-- The fit on a plateau is the exact two-sided compression of the given self-adjoint operator. -/
theorem plateauFit (b : Plateau) (D : Spectrum H) (j : ℕ) (scale : ℝ)
    (K : Op H) (hK : IsSelfAdjoint K) :
    let T := b.window D j scale
    ∃ F : Spectrum H, F.operator = everywhere (T * K * T) ∧ bothSides T (T * K * T) ∧
      ∀ t : ℝ, ∀ v : H.E, F.bounded (fun e => cis (t * e)) v =
        exp (((t : ℂ) * Complex.I) • (T * K * T)) v := by
  let T := b.window D j scale
  have hT : IsSelfAdjoint T := (plateauWindow_spec b D j scale).1
  obtain ⟨F, hF, hphase⟩ := boundedSelfAdjointSpectrum (T * K * T) (hK.conjugate_self hT)
  exact ⟨F, hF, ⟨K, hK, rfl⟩, hphase⟩

end QG.Scalar.Fields
