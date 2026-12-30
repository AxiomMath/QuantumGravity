import QG.Scalar.Geometry.Dirichlet.RelativeFlow

/-! Uniform physical accuracy from the forced relative-energy estimate. -/

noncomputable section

open Set

namespace QG.Scalar.Laboratory

open private gronwall_two_sided from QG.Scalar.Geometry.Dirichlet.RelativeFlow

set_option autoImplicit false

/-- A single tolerance for the initial distance and the forcing controls
the distance on every shorter closed signed interval. -/
theorem newton_relative_accuracy_until {K τ ε : ℝ} (hK : 0 ≤ K) (_hτ : 0 ≤ τ) (hε : 0 < ε) :
    ∃ η > (0 : ℝ), ∀ {T : ℝ}, 0 ≤ T → T ≤ τ →
      ∀ {f d : ℝ → ℝ}, d 0 ≤ η →
      (∀ t, |t| ≤ T → 0 ≤ d t ∧ d t ^ 2 / 2 ≤ f t ∧ f t ≤ 2 * d t ^ 2 ∧
        HasDerivAt f (deriv f t) t ∧ |deriv f t| ≤ (2 * K + 4) * f t + 2 * η ^ 2) →
      ∀ t, |t| ≤ T → d t ≤ ε := by
  let C := 2 * K + 4
  have hC : 2 ≤ C := by dsimp only [C]; linarith
  let E := Real.exp (C * τ)
  have hE : 0 < E := Real.exp_pos _
  let η := ε / Real.sqrt (6 * E)
  have hDen : 0 < Real.sqrt (6 * E) := Real.sqrt_pos.2 (by positivity)
  have hScale : 6 * η ^ 2 * E = ε ^ 2 := by
    dsimp only [η]
    rw [div_pow, Real.sq_sqrt (by positivity : 0 ≤ 6 * E)]
    field_simp
  refine ⟨η, div_pos hε hDen, ?_⟩
  intro T hT hTτ f d hInitial hEnergy t ht
  let g (s : ℝ) := f s + η ^ 2
  have hg (s : ℝ) (hs : |s| ≤ T) : 0 ≤ g s := by
    have hf := (div_nonneg (sq_nonneg (d s)) zero_le_two).trans (hEnergy s hs).2.1
    exact add_nonneg hf (sq_nonneg η)
  have hDeriv (s : ℝ) (hs : s ∈ Icc (-T) T) : HasDerivAt g (deriv f s) s :=
    (hEnergy s (abs_le.mpr hs)).2.2.2.1.add_const _
  have hBound (s : ℝ) (hs : s ∈ Icc (-T) T) :
      ‖deriv f s‖ ≤ C * ‖g s‖ := by
    have hs' := abs_le.mpr hs
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hg s hs')]
    calc
      _ ≤ C * f s + 2 * η ^ 2 := (hEnergy s hs').2.2.2.2
      _ ≤ C * f s + C * η ^ 2 :=
        add_le_add (le_refl _) (mul_le_mul_of_nonneg_right hC (sq_nonneg η))
      _ = C * g s := by dsimp only [g]; ring
  have h0 : |(0 : ℝ)| ≤ T := by simpa only [abs_zero] using hT
  have hg0 : g 0 ≤ 3 * η ^ 2 := by
    have hSquare0 := pow_le_pow_left₀ (hEnergy 0 h0).1 hInitial 2
    dsimp only [g]
    linarith only [(hEnergy 0 h0).2.2.1, hSquare0]
  have hGr : g t ≤ g 0 * Real.exp (C * |t|) := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hg t ht), abs_of_nonneg (hg 0 h0)] using
      gronwall_two_sided hDeriv hBound ht
  have hExp : Real.exp (C * |t|) ≤ E :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (ht.trans hTτ) (by linarith only [hC]))
  have hSquare : d t ^ 2 ≤ ε ^ 2 := calc
    _ ≤ 2 * g t := by dsimp only [g]; linarith only [(hEnergy t ht).2.1, sq_nonneg η]
    _ ≤ 2 * (g 0 * Real.exp (C * |t|)) := mul_le_mul_of_nonneg_left hGr zero_le_two
    _ ≤ 2 * (3 * η ^ 2 * E) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul hg0 hExp (Real.exp_pos _).le (by positivity)) zero_le_two
    _ = 6 * η ^ 2 * E := by ring
    _ = ε ^ 2 := hScale
  exact le_of_pow_le_pow_left₀ (n := 2) (by decide) hε.le hSquare

/-- A single tolerance for the initial distance and the forcing controls
the distance uniformly over the closed signed interval. -/
theorem newton_relative_accuracy {K T ε : ℝ} (hK : 0 ≤ K) (hT : 0 ≤ T) (hε : 0 < ε) :
    ∃ η > (0 : ℝ), ∀ {f d : ℝ → ℝ}, d 0 ≤ η →
      (∀ t, |t| ≤ T → 0 ≤ d t ∧ d t ^ 2 / 2 ≤ f t ∧ f t ≤ 2 * d t ^ 2 ∧
        HasDerivAt f (deriv f t) t ∧ |deriv f t| ≤ (2 * K + 4) * f t + 2 * η ^ 2) →
      ∀ t, |t| ≤ T → d t ≤ ε := by
  obtain ⟨η,hη,close⟩ := newton_relative_accuracy_until hK hT hε
  exact ⟨η,hη,close hT le_rfl⟩

end QG.Scalar.Laboratory
