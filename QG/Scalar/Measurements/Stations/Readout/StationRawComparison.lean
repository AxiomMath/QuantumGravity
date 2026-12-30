import QG.Canonical.Stations
import QG.Scalar.Laboratory.Controls.LabTerminalPrivacy
import QG.Scalar.BlackHoles.Records.Memory.Stability

/-! Complete receiver comparisons on the actual record and oscillator memory. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Shares QG.ScalarModel.Null QG.Canonical.Stations
open QG.Witness QG.Recognition QG.Scalar.Records

open private localTestBlock_sub localTestOp_read localTestOp_norm
  from QG.Scalar.Laboratory.Controls.LabTerminalPrivacy

set_option autoImplicit false

variable {H K : Hilbert} {M : Algebra K} {Φ Ψ Ξ : Pull H K} {δ ε : ℝ}

/-- A complete-error comparison bounds every canonical matrix test on the
specified algebra at the same cost. -/
theorem station_restrictedError_of_errorLE (h : ErrorLE Φ Ψ δ) :
    restrictedError Φ Ψ M δ := by
  obtain ⟨C, D, hp, hδ⟩ := h
  refine ⟨⟨C, fun B => (hp B).1⟩, ⟨D, fun B => (hp B).2⟩, ?_⟩
  intro n ρ A _ hn
  obtain ⟨τ, hτ⟩ := marginalExists ρ
  obtain ⟨σ, hσ, _⟩ := extendedState C ρ
  obtain ⟨ν, hν, _⟩ := extendedState D ρ
  let B : Op (joint K (Fin n)) := ∑ i, ∑ j, unitBlock i j (A i j)
  have hΦ (i j : Fin n) : block ρ i j (Φ (A i j)) = block σ i j (A i j) := by
    rw [(hp _).1, hσ i j]
  have hΨ (i j : Fin n) : block ρ i j (Ψ (A i j)) = block ν i j (A i j) := by
    rw [(hp _).2, hν i j]
  simp only [localTestBlock_sub, hΦ, hΨ, Finset.sum_sub_distrib, ← localTestOp_read]
  exact (le_csSup (unitBound σ ν)
    ⟨B, Set.mem_univ _, localTestOp_norm A hn, rfl⟩).trans
    ((le_completeError (Set.mem_univ τ) hτ hσ hν).trans hδ)

private theorem station_matrixTest_triangle {n : ℕ} (ρ : Density (Idle H (Fin n)))
    (a b c : Fin n → Fin n → Op H) :
    ‖∑ i, ∑ j, block ρ i j (a i j - c i j)‖ ≤
      ‖∑ i, ∑ j, block ρ i j (a i j - b i j)‖ +
      ‖∑ i, ∑ j, block ρ i j (b i j - c i j)‖ := by
  have hsum :
      (∑ i, ∑ j, block ρ i j (a i j - c i j)) =
        (∑ i, ∑ j, block ρ i j (a i j - b i j)) +
        (∑ i, ∑ j, block ρ i j (b i j - c i j)) := by
    simp only [← Finset.sum_add_distrib, localTestBlock_sub, sub_add_sub_cancel]
  rw [hsum]
  exact norm_add_le _ _

theorem station_restrictedError_triangle (h₁ : restrictedError Φ Ψ M δ)
    (h₂ : restrictedError Ψ Ξ M ε) : restrictedError Φ Ξ M (δ + ε) := by
  refine ⟨h₁.1, h₂.2.1, fun n ρ A hA hBound => ?_⟩
  exact (station_matrixTest_triangle ρ (fun i j => Φ (A i j)) (fun i j => Ψ (A i j))
    (fun i j => Ξ (A i j))).trans (add_le_add (h₁.2.2 n ρ A hA hBound) (h₂.2.2 n ρ A hA hBound))

variable {c : Constants} {x : Realized c} {w : Field x}
  {e : QG.Canonical.Background x} {χ : Test} {b : ℝ} {Harm : Harmonics}
  {P : Prior e χ b Harm} {S : History → Tangent} {N : ℕ} {k : Scale N}
  {A : Slots P k} {C₅ : Encoder} {E : Code k C₅} {θ : P.box} {L C : ℝ}
  {T : PilotPlan w P N L C}

/-- Compare the masked receiver to the five-disk receiver on the masked
memory, including its public record. Any remaining sharp-read discrepancy
is charged once, on this same algebra. -/
theorem received_restrictedError_of_sharp_error
    (D : Reader w S A T) (W : Writer w S P A E θ L C) (M : Mask)
    {ΨM Ψ₅ : Pull k.Message D.output} {η η' κ : ℝ}
    (hM : ErrorLE (received D W M) ΨM η)
    (hFive : ErrorLE (received D W five) Ψ₅ η')
    (hSharp : restrictedError ΨM Ψ₅ (memoryAlgebra D M) κ) :
    restrictedError (received D W M) (received D W five) (memoryAlgebra D M) (η + κ + η') :=
  station_restrictedError_triangle
    (station_restrictedError_triangle (station_restrictedError_of_errorLE hM) hSharp)
    (station_restrictedError_of_errorLE (ErrorLE_symm hFive))

/-- Agreement of the sharp reads on the literal masked memory gives the
two comparison costs for all matrix tests on that memory. -/
theorem received_restrictedError_of_sharp_agree
    (D : Reader w S A T) (W : Writer w S P A E θ L C) (M : Mask)
    {ΨM Ψ₅ : Pull k.Message D.output} {η η' : ℝ}
    (hM : ErrorLE (received D W M) ΨM η)
    (hFive : ErrorLE (received D W five) Ψ₅ η')
    (hSharp : ∀ B ∈ memoryAlgebra D M, ΨM B = Ψ₅ B) :
    restrictedError (received D W M) (received D W five) (memoryAlgebra D M) (η + η') := by
  have h₁ := station_restrictedError_of_errorLE (M := memoryAlgebra D M) hM
  have h₂ := station_restrictedError_of_errorLE (M := memoryAlgebra D M) (ErrorLE_symm hFive)
  have hZero : restrictedError ΨM Ψ₅ (memoryAlgebra D M) 0 := by
    refine ⟨h₁.2.1, h₂.1, fun n ρ B hB _ => ?_⟩
    have hz (i j : Fin n) : block ρ i j (0 : Op k.Message) = 0 := by
      simpa only [sub_self] using localTestBlock_sub ρ i j (0 : Op k.Message) 0
    simp only [hSharp _ (hB _ _), sub_self, hz, Finset.sum_const_zero, norm_zero, le_refl]
  simpa only [add_zero] using received_restrictedError_of_sharp_error D W M hM hFive hZero

end QG.Scalar.Measurements.Stations
