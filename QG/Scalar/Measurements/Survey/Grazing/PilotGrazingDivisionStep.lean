import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingDemod
import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingFrozenDivision
import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingPolynomialLinear

/-! Remove one scalar odd tensor and retain all four tensor constraints on the remainder. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open Set QG.ScalarModel QG.Scalar.Laboratory.NativePilotAdmission
open scoped SchwartzMap

set_option autoImplicit false
set_option maxHeartbeats 1100000

private theorem grazingDivisionStepFromFrozen {A : Set 𝓢(Space3, ℂ)} (hA : IsCompact A) (R : ℝ) :
    ∃ V : Set 𝓢(Space3, ℂ), IsCompact V ∧ ∀ l : ℝ, 1 ≤ l →
    ∀ (w : ℝ) (y p : Space3), ‖y‖ ≤ R → ‖p‖ ≤ 2 →
    ∀ (H : Axis → Axis → 𝓢(Space3, ℂ)) (f : 𝓢(Space3, ℂ)), f ∈ A →
    (∀ i j : Axis, ∃ g ∈ A, ∀ X,
      (w:ℂ)*H i j X = pilotGrazingOddSymbol y p i j * f X + (l:ℂ)⁻¹*g X) →
    f ∈ V ∧ ∃ G : Axis → Axis → 𝓢(Space3, ℂ), (∀ i j, G i j ∈ V) ∧
    ∀ i j x, (w:ℂ) * pilotGrazingModulate l y p (H i j) x =
      grazingPolynomialTensor i j (pilotGrazingModulate l y p (((l:ℂ)⁻¹ ^ 6) • f)) x +
      (l:ℂ)⁻¹ * pilotGrazingModulate l y p (G i j) x := by
  obtain ⟨B,hB,demod⟩ := pilotGrazingDemod hA R
  let sub : 𝓢(Space3, ℂ) × 𝓢(Space3, ℂ) → 𝓢(Space3, ℂ) := fun z => z.1 - z.2
  refine ⟨A ∪ (sub '' (A ×ˢ B)),hA.union ((hA.prod hB).image (continuous_fst.sub continuous_snd)),?_⟩
  intro l hl w y p hy hp₂ H f hf hMain
  choose u hu huEq using hMain
  choose v hv hvEq using demod l hl y p hy hp₂ f hf
  let G := fun i j => u i j - v i j
  have hG (i j) : G i j ∈ sub '' (A ×ˢ B) := ⟨(u i j,v i j),⟨hu i j,hv i j⟩,rfl⟩
  let a := pilotGrazingModulate l y p (((l:ℂ)⁻¹ ^ 6) • f)
  have hStep (i j : Axis) (x : Space3) :
      (w:ℂ) * pilotGrazingModulate l y p (H i j) x = grazingPolynomialTensor i j a x +
        (l:ℂ)⁻¹ * pilotGrazingModulate l y p (G i j) x := by
    dsimp only [a]
    rw [hvEq]
    simp only [pilotGrazingModulate,G,smul_apply,smul_eq_mul,add_apply,sub_apply]
    rw [mul_left_comm (w:ℂ),huEq]
    ring
  exact ⟨Or.inl hf, G, fun i j => Or.inr (hG i j), hStep⟩

private theorem grazingDivisionRemainder_eq {l w : ℝ} (hl : 1 ≤ l) {y p : Space3}
    {H G : Axis → Axis → 𝓢(Space3, ℂ)} {P : Axis → Axis → Space3 → ℂ}
    (hStep : ∀ i j x, (w:ℂ) * pilotGrazingModulate l y p (H i j) x =
      P i j x + (l:ℂ)⁻¹ * pilotGrazingModulate l y p (G i j) x) :
    (fun i j x => (l:ℂ) * ((w:ℂ) * pilotGrazingModulate l y p (H i j) x - P i j x)) =
      (fun i j => pilotGrazingModulate l y p (G i j)) := by
  funext i j x
  have hn := Complex.ofReal_ne_zero.mpr (zero_lt_one.trans_le hl).ne'
  rw [hStep, add_sub_cancel_left, ← mul_assoc, mul_inv_cancel₀ hn, one_mul]

/-- After removing the principal polarization the normalized remainder
is again a modulated odd tensor in a fixed compact family. -/
theorem pilotGrazingDivisionStep {U : Set 𝓢(Space3, ℂ)} (hU : IsCompact U)
    {R α : ℝ} (hR : 1 ≤ R) (hα : 0 < α) :
    ∃ V : Set 𝓢(Space3, ℂ), IsCompact V ∧ ∀ l : ℝ, 1 ≤ l →
    ∀ {w : ℝ}, 0 < w → w ≤ 1 → ∀ y p : Space3,
    ‖y‖ ≤ R → 1/2 ≤ ‖p‖ → ‖p‖ ≤ 2 → α*w ≤ ‖grazingCross y p‖^2 →
    ∀ H : Axis → Axis → 𝓢(Space3, ℂ), (∀ i j, H i j ∈ U) →
    PilotGrazingOddTensor (fun i j => pilotGrazingModulate l y p (H i j)) →
    ∃ f ∈ V, ∃ G : Axis → Axis → 𝓢(Space3, ℂ), (∀ i j, G i j ∈ V) ∧
    PilotGrazingOddTensor (fun i j => pilotGrazingModulate l y p (G i j)) ∧
    ∀ i j x, (w:ℂ) * pilotGrazingModulate l y p (H i j) x =
      grazingPolynomialTensor i j (pilotGrazingModulate l y p (((l:ℂ)⁻¹ ^ 6) • f)) x +
      (l:ℂ)⁻¹ * pilotGrazingModulate l y p (G i j) x := by
  obtain ⟨A, hA, freeze⟩ := pilotGrazingFrozenDivision hU hR hα
  obtain ⟨V, hV, step⟩ := grazingDivisionStepFromFrozen hA R
  refine ⟨V, hV, ?_⟩
  intro l hl w hw hw₁ y p hy hp hp₂ hCross H hH hOdd
  obtain ⟨f, hf, hMain⟩ := freeze l hl hw hw₁ y p hy hp hp₂ hCross H hH hOdd
  obtain ⟨hfV, G, hG, hStep⟩ := step l hl w y p hy hp₂ H f hf hMain
  refine ⟨f, hfV, G, hG, ?_, hStep⟩
  have hScaled := ((hOdd.mul (w:ℂ)).sub
    (pilotGrazingOddTensor (pilotGrazingModulate_smooth l y p (((l:ℂ)⁻¹ ^ 6) • f)))).mul (l:ℂ)
  rw [← grazingDivisionRemainder_eq hl hStep]
  exact hScaled

end QG.Scalar.Measurements.Stations
