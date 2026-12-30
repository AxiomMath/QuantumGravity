import QG.Scalar.Measurements.Stations.Writing.StationEquipmentLabs
import QG.Scalar.Measurements.Stations.Writing.StationEvolutionIdle
import QG.Scalar.BlackHoles.Records.Memory.Prefixes

noncomputable section

open QG.ScalarModel QG.Witness QG.Recognition

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

open scoped InnerProductSpace
open Records (left_injective)

private theorem stationEvolutionGenerator_skew {H I Y : Hilbert} (J : Split H I Y)
    (z : I.E) (hz : ‖z‖ = 1) (G : ℝ → Op H) (V : ℝ → Unitary Y Y)
    (hd : ∀ s v, HasDerivAt (fun r => V r v) (J.left.pull (G s) (V s v)) s)
    (s : ℝ) : (G s).adjoint = -G s := by
  let B := J.left.pull (G s)
  have hZero (u v : Y.E) : ⟪u, B v⟫_ℂ + ⟪B u, v⟫_ℂ = 0 := by
    let p := (V s).symm u
    let q := (V s).symm v
    have hConst : HasDerivAt (fun r => ⟪V r p, V r q⟫_ℂ) 0 s :=
      (hasDerivAt_const s ⟪p, q⟫_ℂ).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun r => (V r).inner_map_map p q)
    simpa only [p, q, LinearIsometryEquiv.apply_symm_apply] using
      ((hd s p).inner ℂ (hd s q)).unique hConst
  have hAdj : B.adjoint = -B := by
    apply ContinuousLinearMap.ext
    intro v
    apply ext_inner_left ℂ
    intro u
    rw [B.adjoint_inner_right, neg_apply, inner_neg_right]
    exact eq_neg_of_add_eq_zero_right (hZero u v)
  apply left_injective J z hz
  rw [pullAdjoint J.left.toOperation, map_neg]
  exact hAdj

variable {H K Y Y₁ Y₂ K₁ K₂ I₁ I₂ : Hilbert}

/-- Lifted unitary evolutions retain the separation of the two laboratories' equipment. -/
theorem stationEvolutionApart (o : H.E) (ho : ‖o‖ = 1)
    (R : Split H K Y) (R₁ : Split H K₁ Y₁) (R₂ : Split H K₂ Y₂)
    (J₁ : Split Y₁ I₁ Y) (J₂ : Split Y₂ I₂ Y)
    (z₁ : I₁.E) (hz₁ : ‖z₁‖ = 1) (z₂ : I₂.E) (hz₂ : ‖z₂‖ = 1)
    (h₁ : ∀ X, R.left.pull X = J₁.left.pull (R₁.left.pull X))
    (h₂ : ∀ X, R.left.pull X = J₂.left.pull (R₂.left.pull X))
    (hs : ∀ A B, Commute (J₁.left.pull (R₁.right.pull A)) (J₂.left.pull (R₂.right.pull B)))
    (G₁ : ℝ → Op Y₁) (G₂ : ℝ → Op Y₂) (V W : ℝ → Unitary Y Y) (a b : ℝ)
    (ha : ∀ v, V a v = v) (hb : ∀ v, W b v = v)
    (hd : ∀ s v, HasDerivAt (fun r => V r v) (J₁.left.pull (G₁ s) (V s v)) s)
    (hw : ∀ s v, HasDerivAt (fun r => W r v) (J₂.left.pull (G₂ s) (W s v)) s)
    (t u : ℝ) : StationEquipmentApart R (unitaryOp (V t)) (unitaryOp (W u)) := by
  have hG₁ := stationEvolutionGenerator_skew J₁ z₁ hz₁ G₁ V hd
  have hG₂ := stationEvolutionGenerator_skew J₂ z₂ hz₂ G₂ W hw
  obtain ⟨A, hA⟩ := stationEvolutionIdle J₁ z₁ hz₁ G₁ hG₁ V a ha hd t
  obtain ⟨B, hB⟩ := stationEvolutionIdle J₂ z₂ hz₂ G₂ hG₂ W b hb hw u
  rw [← hA, ← hB]
  exact stationEquipmentLabs o ho R R₁ R₂ J₁ J₂ h₁ h₂ hs A B

end QG.Scalar.Measurements.Stations
