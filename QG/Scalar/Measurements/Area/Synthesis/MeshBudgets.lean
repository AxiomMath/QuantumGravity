import QG.Scalar.Measurements.Area.Synthesis.MeshEvents

/-! Elementary budgets for the Gaussian event cutoffs and raw fourth
norms, stated directly at the synthesis scale. -/

noncomputable section

namespace QG.Scalar.Measurements.Area.Synthesis

/-- Counts of linear and Wick variables can be paid before choosing
their respective clipping radii. -/
theorem mesh_good_event_mass_budget {n m : ℕ} {A W p q R : ℝ}
    (hn : (n : ℝ) ≤ Real.exp p) (hm : (m : ℝ) ≤ Real.exp q)
    (hA : p + 2 * Real.log 2 + R ≤ A^2 / 2)
    (hW : q + 2 * Real.log 2 + R ≤ (W - 1) / 4) :
    (n : ℝ) * (2 * Real.exp (-A^2 / 2)) +
      (m : ℝ) * (2 * Real.exp ((1 - W) / 4)) ≤ Real.exp (-R) := by
  have h₁ : (n : ℝ) * (2 * Real.exp (-A^2 / 2)) ≤
      Real.exp (-R) / 2 := by
    calc
      _ ≤ Real.exp p * (2 * Real.exp (-A^2 / 2)) := by gcongr
      _ = Real.exp (p + Real.log 2 - A^2 / 2) := by
        rw [sub_eq_add_neg, Real.exp_add, Real.exp_add, Real.exp_log (by norm_num)]
        ring
      _ ≤ Real.exp (-R - Real.log 2) := Real.exp_le_exp.mpr (by linarith only [hA])
      _ = _ := by rw [Real.exp_sub, Real.exp_log (by norm_num)]
  have h₂ : (m : ℝ) * (2 * Real.exp ((1 - W) / 4)) ≤
      Real.exp (-R) / 2 := by
    calc
      _ ≤ Real.exp q * (2 * Real.exp ((1 - W) / 4)) := by gcongr
      _ = Real.exp (q + Real.log 2 + (1 - W) / 4) := by
        rw [Real.exp_add, Real.exp_add, Real.exp_log (by norm_num)]
        ring
      _ ≤ Real.exp (-R - Real.log 2) := Real.exp_le_exp.mpr (by linarith only [hW])
      _ = _ := by rw [Real.exp_sub, Real.exp_log (by norm_num)]
  linarith only [h₁, h₂]

/-- Given logarithmic fourth-norm cost (P), a bad event of mass at
most (e^{-4(P+U^2+log 2)}) pays half of the monomial error budget. -/
theorem mesh_exceptional_exp_budget {Q prob P U : ℝ}
    (hFourth : Q ≤ Real.exp P) (hMass : prob ≤ Real.exp (-4*(P + U^2 + Real.log 2))) :
    Q * Real.sqrt (Real.sqrt prob) ≤ Real.exp (-U^2) / 2 := by
  have hs (t : ℝ) : Real.sqrt (Real.exp t) = Real.exp (t/2) := by
    apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (Real.exp_pos _).le).mp
    rw [Real.sq_sqrt (Real.exp_pos _).le, pow_two, ← Real.exp_add]
    congr 1
    ring
  calc
    _ ≤ Real.exp P * Real.sqrt (Real.sqrt (Real.exp (-4*(P+U^2+Real.log 2)))) :=
      mul_le_mul hFourth (Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hMass)) (Real.sqrt_nonneg _)
        (Real.exp_pos _).le
    _ = _ := by
      rw [hs, hs, ← Real.exp_add,
        show P + -4 * (P + U^2 + Real.log 2) / 2 / 2 = -U^2 - Real.log 2 by ring,
        Real.exp_sub, Real.exp_log (by norm_num)]

end QG.Scalar.Measurements.Area.Synthesis
