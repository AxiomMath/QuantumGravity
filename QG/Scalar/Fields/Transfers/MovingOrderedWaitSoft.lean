import QG.Scalar.Fields.Transfers.MovingOrderedWaitShell
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-! The biased slack gate and ordered combination of the two soft copies. -/

noncomputable section

open scoped Polynomial

namespace QG.Scalar.Fields

open ScalarModel
open scoped InnerProductSpace

variable {H : Hilbert}

/-- The slack includes the selected biased polynomial. The second term
is the measured regularized length correction. -/
def movingOrderedWait_slack (mass lengthCorrection : Op H) : Op H :=
  mass + lengthCorrection

/-- The sine and cosine of the measured defect keep their order around
the slack polynomial and the lower step. -/
def movingOrderedWait_slackGate (p : ℝ[X]) (slack sine cosine step : Op H) : Op H :=
  sine ^ 2 + cosine * step * Polynomial.aeval slack p * step * cosine

/-- The real slack polynomial stays between zero and one when its values
do so on a compact interval containing the measured biased spectrum.
The ordered sine-cosine gate and its complement are both contractions. -/
theorem movingOrderedWait_slackGate_contractions (p : ℝ[X]) (slack J K U : Op H)
    (hSlack : IsSelfAdjoint slack) (hJ : IsSelfAdjoint J) (hK : IsSelfAdjoint K)
    (hU : IsSelfAdjoint U) (hTrig : J^2 + K^2 = 1) (hUB : ‖U‖ ≤ 1)
    {B : ℝ} (hB : ‖slack‖ ≤ B) (hp : ∀ x ∈ Set.Icc (-B) B, p.eval x ∈ Set.Icc (0 : ℝ) 1) :
    let W := movingOrderedWait_slackGate p slack J K U
    0 ≤ W ∧ W ≤ 1 ∧ ‖W‖ ≤ 1 ∧ ‖1-W‖ ≤ 1 := by
  rcases subsingleton_or_nontrivial H.E with h | h
  · intro W
    have hz : W = 0 := Subsingleton.elim _ _
    have h₁ : (1 : Op H) = 0 := Subsingleton.elim _ _
    simp only [hz,h₁,le_refl,sub_zero,norm_zero,zero_le_one,and_self]
  let Q : Op H := Polynomial.aeval slack p
  have hQ : 0 ≤ Q ∧ Q ≤ 1 := by
    have hEval (x : ℝ) (hx : x ∈ spectrum ℝ slack) : p.eval x ∈ Set.Icc (0 : ℝ) 1 := by
      apply hp
      exact abs_le.mp ((Real.norm_eq_abs x) ▸ (spectrum.norm_le_norm_of_mem hx).trans hB)
    dsimp only [Q]
    rw [← cfc_polynomial p slack hSlack]
    exact ⟨cfc_nonneg fun x hx => (hEval x hx).1, cfc_le_one _ _ fun x hx => (hEval x hx).2⟩
  have hUU : U * U ≤ (1 : Op H) := by
    apply (CStarAlgebra.norm_le_one_iff_of_nonneg _ hU.mul_self_nonneg).mp
    exact (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_right hUB (norm_nonneg _)).trans
      (by simpa only [one_mul] using hUB))
  have hUQ : 0 ≤ U*Q*U := hU.conjugate_nonneg hQ.1
  have hUQ₁ : U*Q*U ≤ 1 := (hU.conjugate_le_conjugate hQ.2).trans (by simpa using hUU)
  let W := movingOrderedWait_slackGate p slack J K U
  have hW : W = J*J + K*(U*Q*U)*K := by
    simp only [W,movingOrderedWait_slackGate,Q,pow_two]
    noncomm_ring
  have hW₀ : 0 ≤ W := by
    rw [hW]
    exact add_nonneg hJ.mul_self_nonneg (hK.conjugate_nonneg hUQ)
  have hW₁ : W ≤ 1 := by
    rw [hW,← hTrig]
    simp only [pow_two]
    exact add_le_add_right (by simpa using hK.conjugate_le_conjugate hUQ₁) _
  exact ⟨hW₀,hW₁,(CStarAlgebra.norm_le_one_iff_of_nonneg _ hW₀).mpr hW₁,
    (CStarAlgebra.norm_le_one_iff_of_nonneg _ (sub_nonneg.mpr hW₁)).mpr (sub_le_self _ hW₀)⟩

/-- The middle polynomial of one selected lower-edge copy. The two
compressed energy insertions are distinct, and the small cut acts on
both sides of the modified energy insertion only. -/
def movingOrderedWait_softCopy (bias gamma beta : ℝ) (M W A E₀ Eν : Op H) : Op H :=
  M - gamma • ((1-W)*M*(1-W)) + W*(bias • M - beta • E₀ - A*Eν*A)*W

/-- Copy one supplies the only exterior sine in the signed correction. -/
def movingOrderedWait_soft (J first second : Op H) : Op H :=
  first + (1/7 : ℝ) • (J*(first-second)*J)

theorem movingOrderedWait_softCopy_selfAdjoint (bias gamma beta : ℝ) {M W A E₀ Eν : Op H}
    (hM : IsSelfAdjoint M) (hW : IsSelfAdjoint W) (hA : IsSelfAdjoint A)
    (hE₀ : IsSelfAdjoint E₀) (hEν : IsSelfAdjoint Eν) :
    IsSelfAdjoint (movingOrderedWait_softCopy bias gamma beta M W A E₀ Eν) := by
  change star (movingOrderedWait_softCopy bias gamma beta M W A E₀ Eν) = _
  simp only [movingOrderedWait_softCopy,star_sub,star_smul,star_mul,star_add,star_one,
    star_trivial,hM.star_eq,hW.star_eq,hA.star_eq,hE₀.star_eq,hEν.star_eq]
  noncomm_ring

theorem movingOrderedWait_soft_selfAdjoint {J first second : Op H}
    (hJ : IsSelfAdjoint J) (h₁ : IsSelfAdjoint first) (h₂ : IsSelfAdjoint second) :
    IsSelfAdjoint (movingOrderedWait_soft J first second) := by
  change star (movingOrderedWait_soft J first second) = _
  simp only [movingOrderedWait_soft,star_add,star_smul,star_sub,star_mul,star_trivial,
    hJ.star_eq,h₁.star_eq,h₂.star_eq,mul_assoc]

private theorem movingOrderedWait_cut_norm {W A : Op H} (hW : ‖W‖ ≤ 1) :
    ‖W*A*W‖ ≤ ‖A‖ := by
  calc
    _ ≤ (‖W‖*‖A‖)*‖W‖ :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ (1*‖A‖)*1 := by gcongr
    _ = _ := by ring

/-- The ordered correction costs the separate energy-row norms with the
literal stage coefficients. The estimate holds on the completed carrier
with no count restriction. -/
theorem movingOrderedWait_softCopy_norm (bias gamma beta : ℝ) {M W A E₀ Eν : Op H}
    (hW : ‖W‖ ≤ 1) (hW' : ‖1-W‖ ≤ 1) (hA : ‖A‖ ≤ 1) :
    ‖movingOrderedWait_softCopy bias gamma beta M W A E₀ Eν‖ ≤
      (1+|bias|+|gamma|)*‖M‖ + |beta| * ‖E₀‖ + ‖Eν‖ := by
  unfold movingOrderedWait_softCopy
  calc
    _ ≤ (‖M‖ + ‖gamma • ((1-W)*M*(1-W))‖) + ‖bias • M - beta • E₀ - A*Eν*A‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) (movingOrderedWait_cut_norm hW))
    _ ≤ (‖M‖ + |gamma| * ‖M‖) + ((|bias| * ‖M‖ + |beta| * ‖E₀‖)+‖Eν‖) := by
      simp only [norm_smul,Real.norm_eq_abs]
      refine add_le_add (add_le_add_right (mul_le_mul_of_nonneg_left
        (movingOrderedWait_cut_norm hW') (abs_nonneg _)) _) ?_
      exact (norm_sub_le _ _).trans (add_le_add
        (by simpa only [norm_smul,Real.norm_eq_abs] using norm_sub_le (bias • M) (beta • E₀))
        (movingOrderedWait_cut_norm hA))
    _ = _ := by ring

theorem movingOrderedWait_soft_norm {J first second : Op H} (hJ : ‖J‖ ≤ 1) :
    ‖movingOrderedWait_soft J first second‖ ≤
      (8/7 : ℝ)*‖first‖ + (1/7 : ℝ)*‖second‖ := by
  unfold movingOrderedWait_soft
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,Real.norm_of_nonneg (by norm_num : 0 ≤ (1/7 : ℝ))]
  calc
    _ ≤ ‖first‖ + (1/7 : ℝ)*(‖first‖+‖second‖) :=
      add_le_add_right (mul_le_mul_of_nonneg_left
        ((movingOrderedWait_cut_norm hJ).trans (norm_sub_le _ _))
          (by norm_num : 0 ≤ (1/7 : ℝ))) _
    _ = _ := by ring

/-- On the unit sine plateau the ordered copy correction preserves the
common column and cancels the cubic radius term with the second edge
at twice the actual radius. -/
theorem movingOrderedWait_soft_cancel_cubic (base cubic e₁ e₂ : Op H) :
    movingOrderedWait_soft 1 (base+cubic+e₁) (base+8 • cubic+e₂) =
      base + (8/7 : ℝ) • e₁ - (1/7 : ℝ) • e₂ := by
  simp only [movingOrderedWait_soft,one_mul,mul_one]
  module

end QG.Scalar.Fields
