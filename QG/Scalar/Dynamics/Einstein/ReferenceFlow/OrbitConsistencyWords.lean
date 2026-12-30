import QG.Scalar.Geometry.Flow.WordNorm
import QG.Scalar.Laboratory.Newton.Flow.NewtonKernelJets
import QG.Scalar.Laboratory.Newton.Flow.NewtonPhysicalStability
import QG.Scalar.Laboratory.Newton.Flow.NewtonSpatialChain

/-! A common order-six energy bound for the gradients used in spatial tests. -/

noncomputable section

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Scattering QG.Scalar.Laboratory Geometry.Dirichlet
open QG.Scalar.Geometry (coordinates_norm_le_xNorm lower_X xNorm_le_coordinates)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

/-- Six strong gradient jets and eight weighted input orders bound the
weighted order-six norm of a smooth representative of the gradient. -/
theorem orbit_consistency_words {B D : ℝ} (hB : 0 ≤ B) (hD : 0 ≤ D) :
    ∃ K ≥ (0 : ℝ), ∀ {f : ↥freeSpace → ℝ}, NewtonKernelPair f →
      (∀ b z, f (newtonTranslate b z) = f z) →
      ∀ {y : Amp}, SmoothEnergy y → xNorm 8 y ≤ B →
        NewtonKernelJets 6 (newtonPoint y) f D D D →
        ∃ g : Amp, SmoothEnergy g ∧ newtonPoint g = newtonGradient f (newtonPoint y) ∧
          xNorm 6 g ≤ K := by
  let A := D * (1+B)^6
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  let S := ∑ n ∈ Finset.range 7, ∑ _ : OrderedFinpartition n, A
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hA
  let C := Real.sqrt (Fintype.card Component)
  have hC : 0 ≤ C := Real.sqrt_nonneg _
  refine ⟨4^6 * (C*S), by positivity, ?_⟩
  intro f hf hInvariant y hy hY hJets
  rw [newton_point_eq (hy 2)] at hJets
  have hSmooth := hJets.gradient.smooth
  obtain ⟨g, hg, hRep⟩ := newton_gradient_smooth_rep hf hSmooth hInvariant hy
  refine ⟨g, hg, by rw [newton_point_eq (hg 2), newton_point_eq (hy 2), hRep], ?_⟩
  refine (xNorm_bound_of_spatialWord 6 (y := g) (M := C*S) ?_).2
  intro n hn a
  have hWord := (spatialWord_iteratedFDeriv (m := 2) hg a).1
  refine ⟨(lower_X (by decide : 0 ≤ 2) hWord).1, ?_⟩
  have hChain := newton_gradient_spatial_chain hf hSmooth hInvariant hy a
  dsimp only at hChain
  rw [← hRep, newton_translate_iteratedFDeriv hg a] at hChain
  let v (p : OrderedFinpartition n) (i : Fin p.length) :=
    trialStrongPoint (spatialWord_iteratedFDeriv (m := 2) hy (a ∘ p.emb i)).1
  let term (p : OrderedFinpartition n) :=
    iteratedFDeriv ℝ p.length (newtonGradient f) (trialStrongPoint (hy 2)) (v p)
  have hTerm (p : OrderedFinpartition n) : ‖term p‖ ≤ A := by
    have hBlock (i : Fin p.length) : ‖v p i‖ ≤ B := by
      have hPart := p.partSize_le i
      have hInput := spatialWord_bound 2 (a ∘ p.emb i) (hy (2 + p.partSize i))
      have hOrder : 2 + p.partSize i ≤ 8 := by omega
      exact (coordinates_norm_le_xNorm hInput.1).trans
        (hInput.2.trans ((lower_X hOrder (hy 8)).2.trans hY))
    have hProd : ∏ i, ‖v p i‖ ≤ (1+B)^6 := calc
      _ ≤ ∏ _ : Fin p.length, (1+B) := Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
        (fun i _ => (hBlock i).trans (by linarith))
      _ = (1+B)^p.length := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ _ := pow_le_pow_right₀ (by linarith) (p.length_le.trans hn)
    exact ((iteratedFDeriv ℝ p.length (newtonGradient f) (trialStrongPoint (hy 2))).le_opNorm
      (v p)).trans (mul_le_mul (hJets.gradient.bound p.length (p.length_le.trans hn))
      hProd (Finset.prod_nonneg fun _ _ => norm_nonneg _) hD)
  have hStrong : ‖trialStrongPoint hWord‖ ≤ S := calc
    _ = ‖∑ p, term p‖ := congrArg norm hChain
    _ ≤ ∑ p, ‖term p‖ := norm_sum_le _ _
    _ ≤ ∑ _ : OrderedFinpartition n, A := Finset.sum_le_sum fun p _ => hTerm p
    _ ≤ S := Finset.single_le_sum (f := fun n => ∑ _ : OrderedFinpartition n, A)
      (fun _ _ => Finset.sum_nonneg fun _ _ => hA) (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))
  calc
    _ ≤ xNorm 2 (spatialWord a g) := (amplitude_norm_of_X hWord).2
    _ ≤ C * ‖trialStrongPoint hWord‖ := xNorm_le_coordinates hWord
    _ ≤ C*S := mul_le_mul_of_nonneg_left hStrong hC

end QG.Scalar.Dynamics.Einstein
