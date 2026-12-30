import QG.Scalar.Laboratory.Newton.Flow.NewtonRelativeChord

/-! Relative-energy differentiation with a velocity defect in a weaker norm. -/

noncomputable section

open Set

namespace QG.Scalar.Laboratory

set_option autoImplicit false

/-- Chordwise Hessian bounds control the relative energy and its time
derivative. The difference of the exact velocities cancels in the
difference of the two gradients, leaving only the defect. -/
theorem newton_relative_derivative {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (F N : V → ℝ) (p q : ℝ → V) (t : ℝ) (a b r : V) (K ε : ℝ)
    (hP : HasDerivAt p a t) (hQ : HasDerivAt q b t) (hK : 0 ≤ K) (_hε : 0 ≤ ε) :
    let d := p t - q t
    let D := fderiv ℝ F
    let A := fderiv ℝ D
    let f := fun s => F (p s) - F (q s) - D (q s) (p s - q s)
    0 ≤ N d → N r ≤ ε →
    (∀ s ∈ Icc (0 : ℝ) 1,
      let x := q t + s • d
      DifferentiableAt ℝ F x ∧ DifferentiableAt ℝ D x ∧
        ((N d)^2 ≤ A x d d ∧ A x d d ≤ 4 * (N d)^2) ∧
        |A x d b - A (q t) b d| ≤ K * (N d)^2 ∧ |A x d r| ≤ 4 * N d * N r) →
    D (p t) (a - b - r) = D (q t) (a - b - r) →
    (N d)^2 / 2 ≤ f t ∧ f t ≤ 2 * (N d)^2 ∧
      HasDerivAt f (deriv f t) t ∧ |deriv f t| ≤ (2 * K + 4) * f t + 2 * ε^2 := by
  intro d D A f hd hr hChord hCancel
  obtain ⟨hLower, hUpper, hTaylor, hDefect⟩ :=
    newton_relative_chord F N (p t) (q t) b r K hChord
  have hStart : q t + (0 : ℝ) • d = q t := by simp
  have hEnd : q t + (1 : ℝ) • d = p t := by
    simp only [one_smul, d]
    abel
  have hq := hChord 0 (left_mem_Icc.mpr zero_le_one)
  have hp := hChord 1 (right_mem_Icc.mpr zero_le_one)
  change DifferentiableAt ℝ F (q t + (0 : ℝ) • d) ∧
    DifferentiableAt ℝ D (q t + (0 : ℝ) • d) ∧ _ at hq
  change DifferentiableAt ℝ F (q t + (1 : ℝ) • d) ∧ _ at hp
  have hqF : DifferentiableAt ℝ F (q t) := hStart ▸ hq.1
  have hqD : DifferentiableAt ℝ D (q t) := hStart ▸ hq.2.1
  have hpF : DifferentiableAt ℝ F (p t) := hEnd ▸ hp.1
  have hEP : HasDerivAt (fun s => F (p s)) (D (p t) a) t :=
    hpF.hasFDerivAt.comp_hasDerivAt_of_eq t hP rfl
  have hEQ : HasDerivAt (fun s => F (q s)) (D (q t) b) t :=
    hqF.hasFDerivAt.comp_hasDerivAt_of_eq t hQ rfl
  have hDQ : HasDerivAt (fun s => D (q s)) (A (q t) b) t :=
    hqD.hasFDerivAt.comp_hasDerivAt_of_eq t hQ rfl
  have hDeriv : HasDerivAt f
      (D (p t) a - D (q t) b - (A (q t) b d + D (q t) (a - b))) t := by
    simpa only [f, d, Pi.sub_apply] using!
      (hEP.sub hEQ).sub (hDQ.clm_apply (hP.sub hQ))
  let Taylor := D (p t) b - D (q t) b - A (q t) b d
  let defect := D (p t) r - D (q t) r
  have hSplit : D (p t) a - D (q t) b - (A (q t) b d + D (q t) (a - b)) =
      Taylor + defect := by
    dsimp only [Taylor, defect]
    simp only [map_sub] at hCancel ⊢
    linarith only [hCancel]
  rw [hSplit] at hDeriv
  have hYoung : 4 * N d * ε ≤ 2 * (N d)^2 + 2 * ε^2 := by
    nlinarith only [sq_nonneg (N d - ε)]
  have hScale : (K + 2) * ((N d)^2 / 2) ≤ (K + 2) * f t :=
    mul_le_mul_of_nonneg_left hLower (by linarith only [hK])
  refine ⟨hLower, hUpper, ?_, ?_⟩
  · rwa [hDeriv.deriv]
  rw [hDeriv.deriv]
  calc
    |Taylor + defect| ≤ |Taylor| + |defect| := abs_add_le _ _
    _ ≤ K * (N d)^2 + 4 * N d * ε :=
      add_le_add hTaylor (hDefect.trans (mul_le_mul_of_nonneg_left hr (by positivity)))
    _ ≤ (K + 2) * (N d)^2 + 2 * ε^2 := by linarith only [hYoung]
    _ ≤ (2 * K + 4) * f t + 2 * ε^2 := by linarith only [hScale]

end QG.Scalar.Laboratory
