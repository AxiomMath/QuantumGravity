import QG.ScalarModel.WordArray
import QG.Foundations.Targets

/-! The nonzero Weyl pairing forces infinite dimension, also before removal. -/

noncomputable section
open scoped InnerProductSpace

namespace QG.Recognition

variable {Z H : Type*} [AddCommGroup Z] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {hbar : ℝ}

/-- A continuum of phases is incompatible with a positive finite dimension d. -/
theorem phaseObstruction (hp : 0 < hbar) {d : ℕ} (hd : 0 < d) :
    ∃ a : ℝ, phase hbar a ^ d ≠ phase hbar (-a) ^ d := by
  have hn : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hb : (hbar : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
  refine ⟨Real.pi * hbar / d, ?_⟩
  unfold phase
  rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
  push_cast
  have h₁ : (d : ℂ) * (-Complex.I * (Real.pi * (hbar : ℂ) / d) / (2 * hbar)) =
      -(Real.pi / 2 * Complex.I) := by field_simp
  have h₂ : (d : ℂ) * (-Complex.I * -(Real.pi * (hbar : ℂ) / d) / (2 * hbar)) =
      Real.pi / 2 * Complex.I := by field_simp
  rw [h₁, h₂, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]
  intro he
  have hi := congrArg Complex.im he
  norm_num at hi

theorem infiniteOfWeyl (S : System Z H hbar)
    (pair : ∀ a : ℝ, ∃ z w, S.sigma z w = a ∧ S.sigma w z = -a) :
    ¬FiniteDimensional ℂ H := by
  intro fin
  have : Nontrivial H := by
    refine ⟨S.vacuum, 0, fun hv => ?_⟩
    have hn := S.normalized
    rw [hv, inner_zero_left] at hn
    exact zero_ne_one hn
  let W := fun z => (S.act (.disp z)).toLinearEquiv.toLinearMap
  have law (z w : Z) :
      LinearMap.det (W z) * LinearMap.det (W w) =
        phase hbar (S.sigma z w) ^ Module.finrank ℂ H * LinearMap.det (W (z + w)) := by
    rw [← LinearMap.det_comp, ← LinearMap.det_smul]
    congr 1
    exact LinearMap.ext (S.weyl z w)
  obtain ⟨a, ha⟩ := phaseObstruction S.hbar_pos (Module.finrank_pos (R := ℂ) (M := H))
  obtain ⟨z, w, hzw, hwz⟩ := pair a
  have hu : LinearMap.det (W (z + w)) ≠ 0 := by
    intro h
    exact (LinearMap.det_eq_zero_iff_ker_ne_bot.mp h)
      (LinearMap.ker_eq_bot.mpr (S.act _).injective)
  apply ha
  apply mul_right_cancel₀ hu
  rw [← hwz, ← hzw, ← law, add_comm z w, ← law, mul_comm]

theorem infiniteOfPair [Module ℝ Z] (S : System Z H hbar)
    (skew : ∀ z w, S.sigma w z = -S.sigma z w)
    (scale : ∀ (t : ℝ) z w, S.sigma (t • z) w = t * S.sigma z w)
    (pair : ∃ z w, S.sigma z w ≠ 0) : ¬FiniteDimensional ℂ H := by
  apply infiniteOfWeyl S
  obtain ⟨z, w, h⟩ := pair
  intro a
  refine ⟨(a / S.sigma z w) • z, w, ?_, ?_⟩
  · rw [scale, div_mul_cancel₀ _ h]
  · rw [skew, scale, div_mul_cancel₀ _ h]

end QG.Recognition
