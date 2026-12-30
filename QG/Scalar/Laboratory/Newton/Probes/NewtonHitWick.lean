import QG.Scalar.Laboratory.Newton.Probes.NewtonHitOverlap
import QG.Scalar.Laboratory.Newton.Probes.NewtonHitSpatial
import QG.Scalar.Laboratory.Newton.Probes.NewtonHitWeak

/-! One contraction in the integral over translations. A single
right annihilation remains after commuting the test annihilator
through the polynomial. Its L² row pays the translation tail. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Laboratory

open ScalarModel Boson

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

variable {n m : ℕ} {ħ : ℝ} {f g : Amp}

private theorem hit_wick_identity (hh : ħ ≠ 0) (hm : n < m)
    (hf : Amplitude f) (hg : Amplitude g) (A : Op completedHilbert) (b : Space3) :
    let R := newtonHitLower m (newtonHitTranslate_valid (-b) hf)
    let Q := newtonHitQ n
    let Φ := newtonHitSpatial ħ b
    newtonHitLetter n hf (Φ (A * newtonHitLower m hg)) =
      Q * Φ ((R * A - A * R) * Q) * (newtonHitLower n (newtonHitTranslate_valid b hg)) := by
  intro R Q Φ
  let L := newtonHitLower m hf
  let Y := newtonHitLower m (newtonHitTranslate_valid b hg)
  have hL : Φ R = L := by
    dsimp only [R,Φ]
    rw [← newtonHitSpatial_lower hh,← newtonHitSpatial_symm,StarRingEquiv.apply_symm_apply]
  have hY : Φ (newtonHitLower m hg) = Y := newtonHitSpatial_lower hh b m hg
  have hQ : Φ Q = Q := (newtonHitSpatial_action hh b univ).count n
  have hYQ : Y * Q = newtonHitLower n (newtonHitTranslate_valid b hg) :=
    newtonHitLower_right hm.le _
  have hPreserve : Q * (Y * Q) = Y * Q := by
    rw [← mul_assoc, newtonHitLower_left hm, newtonHitLower_right (Nat.le_succ n),hYQ]
  have hCCR : L * Y * Q = Y * L * Q := sub_eq_zero.mp (by
    rw [← sub_mul]
    exact (newton_hit_ccr hm hf (newtonHitTranslate_valid b hg)).1)
  rw [newtonHitLetter_eq hf hm, map_mul, hY, map_mul, map_sub, map_mul, map_mul,
    hL, hQ,← hYQ,mul_assoc Q _ (Y * Q),mul_assoc _ Q (Y * Q),hPreserve]
  have hEq : L * (Φ A * Y) - Φ A * Y * L =
      (L * Φ A - Φ A * L) * Y + Φ A * (L * Y - Y * L) := by
    rw [sub_mul,mul_sub]
    simp only [mul_assoc]
    abel
  change Q * (L * (Φ A * Y) - Φ A * Y * L) * Q = _
  rw [hEq,mul_assoc,add_mul,mul_assoc (Φ A),sub_mul (L * Y) (Y * L) Q,hCCR,sub_self,mul_zero,add_zero]
  simp only [mul_assoc]

/-- A contact is read on a reached band or on a disjoint shell.
In the second case the contracted row vanishes exactly. -/
theorem newton_hit_wick (hh : ħ ≠ 0) {V W : Set Space3}
    {M : Submodule ℂ (Op completedHilbert)}
    (region : (W ⊆ V ∧ M = newtonHitSpace V n) ∨ (Disjoint W V ∧ M = ⊥))
    {A : ℕ → Op completedHilbert} (ha : A ∈ newtonHitBounded W)
    (hg : Amplitude g) (hW : ∀ᵐ k ∂volume, k ∉ W → g k = 0)
    {K : ℝ} (hSup : ∀ i, ∀ᵐ k ∂volume, ‖g k i‖ ≤ K)
    (T : Op completedHilbert)
    (hT : ∀ᶠ m in atTop, ∀ x y : completedHilbert.E,
      let P := newtonHitQ (n+1)
      let F := fun b => newtonHitSpatial ħ b (A m * newtonHitLower m hg)
      Integrable (fun b => ⟪P x,F b (P y)⟫_ℂ) ∧
      ⟪P x,T (P y)⟫_ℂ = ∫ b, ⟪P x,F b (P y)⟫_ℂ) :
    NewtonHitContact V n M T := by
  intro f hf hV
  let P := newtonHitQ (n+1)
  let B := A * (fun l => newtonHitLower l hg)
  have hB : B ∈ newtonHitAlgebra W :=
    (newtonHitAlgebra W).mul_mem (newtonHitBounded_le W ha) (newtonHitAlgebra_lower hg hW)
  obtain ⟨_,Z,_,_,_,hZ⟩ := newtonHitAlgebra_stable hB (n+1)
  obtain ⟨m,hm,hI,hBound,hStab⟩ := ((eventually_gt_atTop n).and
    (hT.and ((newton_hit_overlap ha hf n).and hZ))).exists
  let R (b : Space3) := newtonHitLower m (newtonHitTranslate_valid (-b) hf)
  let J (b : Space3) := (R b * A m - A m * R b) * newtonHitQ n
  let F (b : Space3) := newtonHitSpatial ħ b (B m)
  let Y (b : Space3) := newtonHitLower n (newtonHitTranslate_valid b hg)
  have hId (b : Space3) : newtonHitLetter n hf (F b) =
      newtonHitQ n * newtonHitSpatial ħ b (J b) * Y b :=
    hit_wick_identity hh hm hf hg (A m) b
  have hClosed : IsClosed (M : Set (Op completedHilbert)) := by
    rcases region with ⟨_,rfl⟩|⟨_,rfl⟩
    · exact newtonHitSpace_closed _ _
    · exact isClosed_singleton
  have hMem (b : Space3) : newtonHitLetter n hf (F b) ∈ M := by
    rcases region with ⟨hSub,rfl⟩|⟨hDis,rfl⟩
    · apply newtonHitLetter_mem hf hV
        ((newtonHitSpatial_action hh b V).algebra (newtonHitAlgebra_mono hSub hB))
      filter_upwards [hZ] with l hl
      have he : B l * P = B m * P := hl.1.trans hStab.1.symm
      have hΦ := (newtonHitSpatial_action hh b V).count (n+1)
      have he' := congrArg (newtonHitSpatial ħ b) he
      rw [map_mul,map_mul] at he'
      dsimp only [P] at he'
      rw [hΦ] at he'
      rw [mul_assoc,he',mul_assoc]
    · have hz : J b = 0 := hBound.2 (hV.mono fun _ h hk => h (Set.disjoint_left.mp hDis hk)) b
      rw [hId,hz,map_zero,mul_zero,zero_mul]
      exact Submodule.zero_mem _
  obtain ⟨C,hC,hRow⟩ := newtonHitLower_translate_memLp n hg hSup
  refine newton_hit_weak_contact n hf M hClosed T F hI
    ((newtonHitLetter_continuous n hf).comp (newtonHitSpatial_continuous hh hB m))
    hMem (g := fun b => ‖J b‖) hBound.1 hC (fun b v => Y b v) hRow ?_
  intro b v
  rw [hId,Real.norm_of_nonneg (norm_nonneg _)]
  let U := newtonHitSpatial ħ b (J b)
  change ‖newtonHitQ n (U (Y b v))‖ ≤ ‖J b‖ * ‖Y b v‖
  exact (((newtonHitQ n).le_opNorm _).trans (mul_le_of_le_one_left
    (norm_nonneg _) (newtonHitQ_le n))).trans (U.le_of_opNorm_le (newtonHitSpatial_norm _ _ _) _)

end QG.Scalar.Laboratory
