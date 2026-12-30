import QG.Scalar.BlackHoles.Binding.Pressure.PressureFourierThreshold

/-! The literal one-particle Fourier threshold on the two retained hard counts. -/

noncomputable section

open MeasureTheory
open scoped ComplexOrder ENNReal
open QG.ScalarModel QG.Recognition QG.Scalar.Geometry
open QG.Scalar.Binding.PressureFourierThreshold QG.Scalar.Binding.PressureHardExterior

namespace QG.Scalar.Binding.PressureFourierCounts

private theorem liftRank {r n : ℕ} {M : ℝ}
    (hn : n ≤ r ^ 8 + r ^ 9) (hr : (r : ℝ) ≤ M) :
    (n : ℝ) ≤ M ^ 8 + M ^ 9 := by
  have hn' : (n : ℝ) ≤ (r : ℝ) ^ 8 + (r : ℝ) ^ 9 := by exact_mod_cast hn
  exact hn'.trans (add_le_add (pow_le_pow_left₀ (Nat.cast_nonneg r) hr 8)
    (pow_le_pow_left₀ (Nat.cast_nonneg r) hr 9))

private theorem twoCount_phaseBudget {H K G : Hilbert} (T : TensorModel K)
    (V : Iso K H) (β X : Op H) (J_H E : Op G)
    (I₈ : G.E →L[ℂ] (T.carrier 8).E) (I₉ : G.E →L[ℂ] (T.carrier 9).E)
    (hβ : IsSelfAdjoint β) (hβ₁ : β * β ≤ 1) (hX₀ : 0 ≤ X) (hX₁ : X ≤ 1)
    (hJβ : projector V * β = projector V) (hJ_H : IsStarProjection J_H)
    (hJ : J_H = sandwich I₈ 1 + sandwich I₉ 1)
    (hSector : ∀ P : Op K, IsStarProjection P →
      let P_H := sandwich I₈ (tensorPower T P 8) + sandwich I₉ (tensorPower T P 9)
      IsStarProjection P_H ∧ J_H * P_H = P_H)
    {M l θ : ℝ} (hl : 0 ≤ l) (hθ : θ ∈ Set.Icc (0 : ℝ) 1)
    (hThreshold :
      let C := sandwich V.toContinuousLinearMap (1 - X)
      ∃ P : Op K, IsStarProjection P ∧ Commute C P ∧
        (1 - P) * C * (1 - P) ≤ θ • (1 - P) ∧ FiniteDimensional ℂ P.toLinearMap.range ∧
        (Module.finrank ℂ P.toLinearMap.range : ℝ) ≤ M)
    (hE :
      let A := sandwich V.toContinuousLinearMap (NormedSpace.exp ((-2 * l) • (β * X * β)))
      J_H * (E * star E) * J_H = sandwich I₈ (tensorPower T A 8) + sandwich I₉ (tensorPower T A 9)) :
    ∃ P_H : Op G, IsStarProjection P_H ∧ J_H * P_H = P_H ∧
      FiniteDimensional ℂ P_H.toLinearMap.range ∧
      (Module.finrank ℂ P_H.toLinearMap.range : ℝ) ≤ M ^ 8 + M ^ 9 ∧
      ‖(J_H - P_H) * E‖ ≤ Real.sqrt (Real.exp (-2 * l) + (1 - Real.exp (-2 * l)) * θ) ∧
      ‖(J_H - P_H) * E‖ ≤ Real.sqrt (Real.exp (-2 * l) + θ) := by
  obtain ⟨P, hP, hCP, hLow, hFin, hRank⟩ := hThreshold
  let P_H : Op G := sandwich I₈ (tensorPower T P 8) + sandwich I₉ (tensorPower T P 9)
  obtain ⟨hP_H, hNested⟩ := hSector P hP
  let : FiniteDimensional ℂ P.toLinearMap.range := hFin
  obtain ⟨hFin_H, hRank_H⟩ := eight_nine_threshold_rank T P P_H I₈ I₉ rfl
  refine ⟨P_H, hP_H, hNested, hFin_H, liftRank hRank_H hRank, ?_⟩
  exact eight_nine_rejection_of_mask T V β X P J_H P_H E I₈ I₉ hβ hβ₁ hX₀ hX₁
    hJβ hJ_H hP_H hNested hJ rfl hP hl hθ hCP hLow hE

set_option maxHeartbeats 500000 in
/-- The literal Fourier threshold feeds the joint eight- and nine-leg
rejection and rank estimates under the installed count identifications. -/
theorem fourierThreshold_twoCounts {G : Hilbert} {s t : Set Space3}
    (hs : MeasurableSet s) (ht : MeasurableSet t) (hμ : volume s < ∞) (hν : volume t < ∞)
    {χ : Space3 → ℝ} (hχm : Measurable χ) (hχ : ∀ x, χ x ∈ Set.Icc (0 : ℝ) 1)
    (hMask : ∀ᵐ x ∂volume, x ∉ t → χ x = 1)
    (T : TensorModel (bandSpace s hs)) (β : Op ambientSpace)
    (hβ : IsSelfAdjoint β) (hβ₁ : β * β ≤ 1)
    (hJβ : projector (bandInclusion s hs) * β = projector (bandInclusion s hs))
    (J_H E : Op G) (I₈ : G.E →L[ℂ] (T.carrier 8).E) (I₉ : G.E →L[ℂ] (T.carrier 9).E)
    (hJ_H : IsStarProjection J_H) (hJ : J_H = sandwich I₈ 1 + sandwich I₉ 1)
    (hSector : ∀ P : Op (bandSpace s hs), IsStarProjection P →
      let P_H := sandwich I₈ (tensorPower T P 8) + sandwich I₉ (tensorPower T P 9)
      IsStarProjection P_H ∧ J_H * P_H = P_H)
    {l θ : ℝ} (hl : 0 ≤ l) (hθ : 0 < θ) (hθ₁ : θ ≤ 1)
    (hE :
      let X : Op ambientSpace := exteriorMask hχm hχ
      let A := sandwich (bandInclusion s hs).toContinuousLinearMap
        (NormedSpace.exp ((-2 * l) • (β * X * β)))
      J_H * (E * star E) * J_H = sandwich I₈ (tensorPower T A 8) + sandwich I₉ (tensorPower T A 9)) :
    let M := (((2 * Real.pi) ^ 3)⁻¹ * (volume s).toReal) * (volume t).toReal / θ
    ∃ P_H : Op G, IsStarProjection P_H ∧ J_H * P_H = P_H ∧
      FiniteDimensional ℂ P_H.toLinearMap.range ∧
      (Module.finrank ℂ P_H.toLinearMap.range : ℝ) ≤ M ^ 8 + M ^ 9 ∧
      ‖(J_H - P_H) * E‖ ≤ Real.sqrt (Real.exp (-2 * l) + (1 - Real.exp (-2 * l)) * θ) ∧
      ‖(J_H - P_H) * E‖ ≤ Real.sqrt (Real.exp (-2 * l) + θ) := by
  let X : Op ambientSpace := exteriorMask hχm hχ
  let V : Iso (bandSpace s hs) ambientSpace := bandInclusion s hs
  let M : ℝ := (((2 * Real.pi) ^ 3)⁻¹ * (volume s).toReal) * (volume t).toReal / θ
  have hX : 0 ≤ X ∧ X ≤ 1 := exteriorMask_positive_contraction hχm hχ
  have hThreshold :
      let C := sandwich V.toContinuousLinearMap (1 - X)
      ∃ P : Op (bandSpace s hs), IsStarProjection P ∧ Commute C P ∧
        (1 - P) * C * (1 - P) ≤ θ • (1 - P) ∧ FiniteDimensional ℂ P.toLinearMap.range ∧
        (Module.finrank ℂ P.toLinearMap.range : ℝ) ≤ M :=
    bandExteriorThreshold hs ht hμ hν hχm hχ hMask hθ
  exact twoCount_phaseBudget (H := ambientSpace) (K := bandSpace s hs) (G := G)
    T V β X J_H E I₈ I₉ hβ hβ₁ hX.1 hX.2 hJβ hJ_H hJ hSector
    (M := M) (l := l) (θ := θ) hl ⟨hθ.le, hθ₁⟩ hThreshold hE

end QG.Scalar.Binding.PressureFourierCounts
