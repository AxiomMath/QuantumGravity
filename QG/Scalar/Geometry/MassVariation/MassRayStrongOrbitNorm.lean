import QG.Scalar.Geometry.MassVariation.MassRayCartesianJetNorm
import QG.Scalar.Geometry.MassVariation.MassRayStrongLinearInverse

/-! Compare the order-six norm with the first six derivatives of the
actual weak translation orbit. -/

noncomputable section
open scoped ContDiff
namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.Geometry

set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 2048

open private piLp_norm_le_sum from QG.Scalar.Geometry.Dirichlet.AuxInputRecovery
open private scalarOrderZeroShift from QG.Scalar.Geometry.MassVariation.MassRayHessianTranslation
open private wordOrbit wordOrbit_bound wordOrbit_zero scalarGradientOrbit_word_of_scalar
  wordIndex_ofFn fromZeroGradient fromZeroGradient_apply from
  QG.Scalar.Geometry.MassVariation.MassRayStrongTranslationOrbit

@[reducible] private local instance : NormedSpace ℝ WeakAuxiliary :=
  PiLp.normedSpace (𝕜 := ℝ) (p := 2) (β := fun _ : AuxiliarySlot => ScalarCompletion 0)

local notation "StrongAux" => (AuxiliarySlot → ScalarCompletion 6)

private def weakSlot (q : AuxiliarySlot) : WeakAuxiliary →L[ℝ] ScalarCompletion 0 :=
  PiLp.proj 2 (fun _ : AuxiliarySlot => ScalarCompletion 0) q

private theorem weakSlot_apply (q : AuxiliarySlot) (u : WeakAuxiliary) : weakSlot q u = u q := rfl

private theorem weakSlot_norm_le (q : AuxiliarySlot) (u : WeakAuxiliary) : ‖weakSlot q u‖ ≤ ‖u‖ :=
  PiLp.norm_apply_le u q

private def strongWeakOrbit (u : StrongAux) (x : Space3) : WeakAuxiliary :=
  weakAuxiliaryShift x (strongAuxiliaryForget u)

private theorem strongWeakOrbit_smooth (u : StrongAux) : ContDiff ℝ 6 (strongWeakOrbit u) :=
  (strongAuxiliaryForget_range_iff _).mp (Set.mem_range_self u)

private theorem weakSlot_strongWeakOrbit (u : StrongAux) (q : AuxiliarySlot) :
    weakSlot q ∘ strongWeakOrbit u =
      fromZeroGradient ∘ scalarGradientOrbit (dirichletForget (Nat.zero_le 6) (u q)) := by
  funext x
  change scalarOrderZeroShift x (dirichletForget (Nat.zero_le 6) (u q)) =
    fromZeroGradient (scalarGradientOrbit (dirichletForget (Nat.zero_le 6) (u q)) x)
  rw [scalarGradientOrbit,fromZeroGradient_apply]

/-- The strong norm controls all six derivatives of the actual weak
translation orbit, by constants of the fixed Cartesian coordinates. -/
theorem weakAuxiliaryShift_strong_norm_iteratedFDeriv_le :
    ∃ C ≥ (0 : ℝ), ∀ (u : StrongAux) (n : ℕ), n ≤ 6 →
      ‖iteratedFDeriv ℝ n (fun x => weakAuxiliaryShift x (strongAuxiliaryForget u)) 0‖ ≤ C * ‖u‖ := by
  let C (n : ℕ) := (Fintype.card (Fin n → Axis) : ℝ) *
    ((Fintype.card AuxiliarySlot : ℝ) * ‖fromZeroGradient‖)
  have hC (n : ℕ) : 0 ≤ C n := by dsimp only [C]; positivity
  refine ⟨∑ n ∈ Finset.range 7, C n, Finset.sum_nonneg (fun n _ => hC n),fun u n hn => ?_⟩
  have hn' : (n : ℕ∞ω) ≤ 6 := by exact_mod_cast hn
  let F := iteratedFDeriv ℝ n (strongWeakOrbit u) 0
  have hcoord (d : Fin n → Axis) (q : AuxiliarySlot) :
      ‖F (fun i => axis (d i)) q‖ ≤ ‖fromZeroGradient‖ * ‖u‖ := by
    let G := scalarGradientOrbit (dirichletForget (Nat.zero_le 6) (u q))
    have he := (weakSlot q).iteratedFDeriv_comp_left (x := (0 : Space3)) (strongWeakOrbit_smooth u).contDiffAt hn'
    rw [weakSlot_strongWeakOrbit] at he
    rw [fromZeroGradient.iteratedFDeriv_comp_left (scalarGradientOrbit_contDiff_of_scalar (u q)).contDiffAt hn'] at he
    have hEval := DFunLike.congr_fun he (fun i : Fin n => axis (d i))
    change fromZeroGradient (iteratedFDeriv ℝ n G 0 (fun i => axis (d i))) =
      F (fun i => axis (d i)) q at hEval
    rw [← hEval, ← spatialDifferentialWord_ofFn_eq_iteratedFDeriv
      ((scalarGradientOrbit_contDiff_of_scalar (u q)).of_le hn') d 0]
    change ‖fromZeroGradient (spatialDifferentialWord G (List.ofFn d) 0)‖ ≤ _
    rw [scalarGradientOrbit_word_of_scalar (u q) (List.ofFn d) (by simpa)]
    exact (fromZeroGradient.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left ((wordOrbit_bound _ _ _).trans (norm_le_pi_norm _ _)) (ContinuousLinearMap.opNorm_nonneg _))
  have haxis (d : Fin n → Axis) : ‖F (fun i => axis (d i))‖ ≤
      ((Fintype.card AuxiliarySlot : ℝ) * ‖fromZeroGradient‖) * ‖u‖ := by
    calc
      _ ≤ ∑ q : AuxiliarySlot, ‖F (fun i => axis (d i)) q‖ := piLp_norm_le_sum _
      _ ≤ ∑ _q : AuxiliarySlot, ‖fromZeroGradient‖ * ‖u‖ := Finset.sum_le_sum (fun q _ => hcoord d q)
      _ = _ := by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_assoc]
  exact (cartesianMultilinear_norm_le F (by positivity) haxis).trans (by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (fun m _ => hC m) (Finset.mem_range.mpr (by omega))) (norm_nonneg _))

/-- Conversely, bounded derivatives of the weak translation orbit
control the full original ordered order-six norm. -/
theorem strong_norm_le_weakAuxiliaryShift_iteratedFDeriv (u : StrongAux) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ n ≤ (6 : ℕ),
      ‖iteratedFDeriv ℝ n (fun x => weakAuxiliaryShift x (strongAuxiliaryForget u)) 0‖ ≤ B) :
    ‖u‖ ≤ (Fintype.card (Orders 6) : ℝ) * B := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro q
  let D := scalarZeroGradient ∘L weakSlot q
  have hD : ‖D‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro w
    rw [one_mul]
    exact (scalarZeroGradient_bound _).trans (weakSlot_norm_le q w)
  let G := scalarGradientOrbit (dirichletForget (Nat.zero_le 6) (u q))
  have heG : G = D ∘ strongWeakOrbit u := rfl
  have hcoord (d : Orders 6) : ‖(u q).val d‖ ≤ B := by
    have hn : (d.1.1 : ℕ∞ω) ≤ 6 := by exact_mod_cast Nat.le_of_lt_succ d.1.2
    have hw : spatialDifferentialWord G (List.ofFn d.2) 0 = (u q).val d := by
      rw [scalarGradientOrbit_word_of_scalar (u q) (List.ofFn d.2) (by simpa using Nat.le_of_lt_succ d.1.2)]
      change wordOrbit (List.ofFn d.2) _ 0 (u q) = _
      rw [wordOrbit_zero, wordIndex_ofFn]
    rw [← hw]
    exact (spatialDifferentialWord_norm_le_iteratedFDeriv
      ((scalarGradientOrbit_contDiff_of_scalar (u q)).of_le hn) d.2 0).trans (by
      change ‖iteratedFDeriv ℝ (d.1.1) G 0‖ ≤ B
      rw [heG]
      have hΓ : ‖iteratedFDeriv ℝ (d.1.1) (strongWeakOrbit u) 0‖ ≤ B := by
        unfold strongWeakOrbit
        exact h _ (Nat.le_of_lt_succ d.1.2)
      refine (D.norm_iteratedFDeriv_comp_left (strongWeakOrbit_smooth u).contDiffAt hn).trans ?_
      calc
        _ ≤ 1 * ‖iteratedFDeriv ℝ (d.1.1) (strongWeakOrbit u) 0‖ :=
          mul_le_mul_of_nonneg_right hD (ContinuousMultilinearMap.opNorm_nonneg _)
        _ ≤ B := by rw [one_mul]; exact hΓ)
  change ‖(u q).val‖ ≤ _
  calc
    _ ≤ ∑ d : Orders 6, ‖(u q).val d‖ := piLp_norm_le_sum _
    _ ≤ ∑ _d : Orders 6, B := Finset.sum_le_sum fun d _ => hcoord d
    _ = _ := by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

end QG.Scalar.Geometry.Dirichlet
