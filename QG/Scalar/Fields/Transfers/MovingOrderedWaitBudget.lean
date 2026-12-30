import QG.Scalar.Fields.Transfers.MovingOrderedWaitSpectrum

/-! Stagewise selection of the two hard fractions and collision onset. -/

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel

variable {H : Hilbert}

namespace MovingOrderedWaitShell

/-- Use the applied two-ended one-body prices directly. An estimate on
the unguarded one-body operator is unnecessary. -/
theorem interaction_applied_norm (A : MovingOrderedWaitShell H) {r F Sa Si : ℝ}
    (hr : 0 ≤ r) (hF : 0 ≤ F) (hU : ‖A.strongGuard‖ ≤ 1)
    (hD : ‖A.massGate‖ ≤ F) (hR : ‖A.hardProjection‖ ≤ 1)
    (hW : ‖A.ordinaryWindow‖ ≤ F)
    (ha : ‖A.upperGuard*A.upper*A.upperGuard‖ ≤ Sa)
    (hi : ‖(A.intermediateAngle*A.intermediateGuard)*A.intermediate*
      (A.intermediateGuard*A.intermediateAngle)‖ ≤ Si) :
    ‖A.interaction r‖ ≤ F^2 * (r*‖A.soft‖ + Sa + Si + ‖A.collision‖) := by
  have hUD : ‖A.strongGuard * A.massGate‖ ≤ F := by
    refine (norm_mul_le _ _).trans ?_
    have h := mul_le_mul hU hD (norm_nonneg _) zero_le_one
    simpa only [one_mul] using h
  have hDU : ‖A.massGate * A.strongGuard‖ ≤ F := by
    refine (norm_mul_le _ _).trans ?_
    have h := mul_le_mul hD hU (norm_nonneg _) hF
    simpa only [mul_one] using h
  have hPW : ‖A.hardProjection * A.ordinaryWindow‖ ≤ F := by
    refine (norm_mul_le _ _).trans ?_
    have h := mul_le_mul hR hW (norm_nonneg _) zero_le_one
    simpa only [one_mul] using h
  have hWP : ‖A.ordinaryWindow * A.hardProjection‖ ≤ F := by
    refine (norm_mul_le _ _).trans ?_
    have h := mul_le_mul hW hR (norm_nonneg _) hF
    simpa only [mul_one] using h
  have hOrd : ‖A.ordinary r‖ ≤ r*‖A.soft‖ + Sa + Si := by
    unfold ordinary
    refine (norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add ?_ ha)) hi)
    rw [norm_smul,Real.norm_of_nonneg hr]
  unfold interaction
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    |>.trans_eq (show F * (r*‖A.soft‖ + Sa + Si) * F + F * ‖A.collision‖ * F =
      F^2 * (r*‖A.soft‖ + Sa + Si + ‖A.collision‖) by ring)
  · calc
      _ ≤ ‖A.strongGuard * A.massGate‖ * ‖A.ordinary r‖ * ‖A.massGate * A.strongGuard‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ F * (r*‖A.soft‖ + Sa + Si) * F := by
        exact mul_le_mul (mul_le_mul hUD hOrd (norm_nonneg _) hF) hDU (norm_nonneg _)
          (mul_nonneg hF ((norm_nonneg _).trans hOrd))
  · calc
      _ ≤ ‖A.hardProjection * A.ordinaryWindow‖ * ‖A.collision‖ *
        ‖A.ordinaryWindow * A.hardProjection‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ F*‖A.collision‖*F := by
        exact mul_le_mul (mul_le_mul_of_nonneg_right hPW (norm_nonneg _)) hWP (norm_nonneg _)
          (mul_nonneg hF (norm_nonneg _))

end MovingOrderedWaitShell

/-- At each stage choose independent positive upper and intermediate
fractions, then a lower radius threshold. All larger radii pay the
prescribed shell budget using the two applied bounds and one
radius-independent hard collision bound. The constants may depend on
the stage but are chosen before its radii and occupation. -/
theorem movingOrderedWait_choose_stage_prices {a ζ Ca Ci Cc δa δi : ℝ}
    (ha : 0 < a) (hζ : 0 < ζ) (hCa : 0 ≤ Ca) (hCi : 0 ≤ Ci)
    (hδa : 0 < δa) (hδi : 0 < δi) :
    ∃ σa ∈ Set.Ioo (0 : ℝ) δa, ∃ σi ∈ Set.Ioo (0 : ℝ) δi, ∃ R ≥ (1 : ℝ),
      ∀ (r : ℝ), R ≤ r → ∀ A : MovingOrderedWaitShell H,
        ‖A.strongGuard‖ ≤ 1 → ‖A.massGate‖ ≤ 2/a →
        ‖A.hardProjection‖ ≤ 1 → ‖A.ordinaryWindow‖ ≤ 2/a →
        ‖A.soft‖ ≤ ζ*a^3/96 →
        ‖A.upperGuard*A.upper*A.upperGuard‖ ≤ 2*r*σa*Ca →
        ‖(A.intermediateAngle*A.intermediateGuard)*A.intermediate*
            (A.intermediateGuard*A.intermediateAngle)‖ ≤ 2*r*σi*Ci →
        ‖A.collision‖ ≤ Cc →
        ‖A.interaction r‖ ≤ ζ*a*r/6 := by
  let b := ζ*a^3/96
  have hb : 0 < b := by dsimp [b]; positivity
  let σa := min (δa/2) (b/(2*(1+Ca)))
  let σi := min (δi/2) (b/(2*(1+Ci)))
  let R := max 1 (Cc/b)
  have hσa : 0 < σa := lt_min (by positivity) (by positivity)
  have hσi : 0 < σi := lt_min (by positivity) (by positivity)
  refine ⟨σa,⟨hσa,(min_le_left _ _).trans_lt (by linarith)⟩,
    σi,⟨hσi,(min_le_left _ _).trans_lt (by linarith)⟩,
    R,le_max_left _ _,?_⟩
  intro r hr A hU hD hP hW hS hA hI hC
  have hr₁ : 0 ≤ r := zero_le_one.trans ((le_max_left 1 (Cc/b)).trans hr)
  have price {C σ δ : ℝ} (hC : 0 ≤ C) (hσ : 0 ≤ σ)
      (he : σ = min (δ/2) (b/(2*(1+C)))) : 2*r*σ*C ≤ r*b := by
    have hd : 0 < 2*(1+C) := by positivity
    have hs : σ * (2*(1+C)) ≤ b :=
      (le_div_iff₀ hd).mp (he ▸ min_le_right _ _)
    have hn : 2*σ*C ≤ b := by linarith
    convert mul_le_mul_of_nonneg_left hn hr₁ using 1; all_goals ring
  have hAa := price hCa hσa.le (δ := δa) rfl
  have hIi := price hCi hσi.le (δ := δi) rfl
  have hCc' : Cc ≤ r*b := (div_le_iff₀ hb).mp ((le_max_right 1 (Cc/b)).trans hr)
  refine (A.interaction_applied_norm hr₁ (by positivity) hU hD hP hW
    (hA.trans hAa) (hI.trans hIi)).trans ?_
  have hS' : r*‖A.soft‖ ≤ r*b := mul_le_mul_of_nonneg_left hS hr₁
  calc
    _ ≤ (2/a)^2 * (4*(r*b)) := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      linarith only [hS',hC.trans hCc']
    _ = _ := by dsimp [b]; field_simp; ring

end QG.Scalar.Fields
