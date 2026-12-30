import QG.Scalar.Fields.Operators.PlateauFit

/-! Absorption of a regular energy plateau by a wider plateau of the same spectrum. -/

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel BH Recognition

variable {H : Hilbert}

/-- The same active-energy spectrum gives exact left and right absorption
when the wide plateau reaches the far edge of the narrow taper. -/
theorem regularPlateau_absorb (D : Spectrum H) (small wide : Plateau) (j : ℕ)
    (scale : ℝ) (h : 2 * small.edge j ≤ wide.edge j) :
    let T := small.window D j scale
    let U := wide.window D j scale
    U * T = T ∧ T * U = T := by
  let f : ℝ → ℂ := fun e => (1 - small.taper j (e / scale) : ℝ)
  let g : ℝ → ℂ := fun e => (1 - wide.taper j (e / scale) : ℝ)
  have hf : IsBoundedBorel f := plateauWindow_borel small j scale
  have hg : IsBoundedBorel g := plateauWindow_borel wide j scale
  have hgf : g * f = f := by
    funext e
    change g e * f e = f e
    by_cases he : e / scale ≤ wide.edge j
    · have hg₁ : g e = 1 := by
        simp [g, (wide.smooth j).2.2.2.2.1 _ he]
      rw [hg₁, one_mul]
    · have hf₀ : f e = 0 := by
        simp [f, (small.smooth j).2.2.2.2.2 _ (h.trans (le_of_lt (lt_of_not_ge he)))]
      simp [hf₀]
  have hfg : f * g = f := (mul_comm f g).trans hgf
  change D.bounded g * D.bounded f = D.bounded f ∧
    D.bounded f * D.bounded g = D.bounded f
  constructor
  · ext v
    change D.bounded g (D.bounded f v) = _
    rw [boundedMul D hg hf, hgf]
  · ext v
    change D.bounded f (D.bounded g v) = _
    rw [boundedMul D hf hg, hfg]

/-- Every inner fit sandwich is unchanged by the wider outer cut. -/
theorem regularPlateau_sandwich (D : Spectrum H) (small wide : Plateau) (j : ℕ)
    (scale : ℝ) (h : 2 * small.edge j ≤ wide.edge j) (K : Op H) :
    let T := small.window D j scale
    let U := wide.window D j scale
    U * (T * K * T) * U = T * K * T := by
  let T := small.window D j scale
  let U := wide.window D j scale
  obtain ⟨hleft, hright⟩ := regularPlateau_absorb D small wide j scale h
  calc
    U * (T * K * T) * U = (U * T) * K * (T * U) := by simp only [mul_assoc]
    _ = T * K * T := by rw [hleft, hright]

end QG.Scalar.Fields
