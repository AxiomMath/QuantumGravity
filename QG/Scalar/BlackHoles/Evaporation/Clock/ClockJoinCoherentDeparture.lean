import QG.Scalar.BlackHoles.Evaporation.Clock.ClockJoinTerminalCount

/-! Transfer a rapid operator error on the occupied input to the
coherent old/new pair without an orientation dimension loss. -/

noncomputable section

open QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw QG.Recognition QG.Witness
open QG.Scalar.Microscopic
open QG.Scalar.Records (ket_inner)
open scoped Classical InnerProductSpace

set_option autoImplicit false

namespace QG.Scalar.Evaporation.ClockJoinCoherentDeparture

open ClockJoinCountWindow ClockJoinPlacedCountWindow ClockJoinCountApproximation

private theorem coherentPair_norm_sq {H K L : Hilbert} (J : Split H K L) {m : ℕ}
    (I : Iso (Dits m) K) (old : Fin m → H.E) :
    ‖∑ j, J.pair (old j) (I (ket j))‖ ^ 2 = ∑ j, ‖old j‖ ^ 2 := by
  have h (i j : Fin m) :
      ⟪I (ket i), I (ket j)⟫_ℂ = if i = j then 1 else 0 := by
    rw [I.inner_map_map]
    by_cases hij : i = j
    · simpa only [ite_eq_left hij] using (ket_inner i j)
    · simpa only [ite_eq_right hij] using (ket_inner i j)
  let v := ∑ j, J.pair (old j) (I (ket j))
  have hInner : ⟪v, v⟫_ℂ = ∑ j, ⟪old j, old j⟫_ℂ := by
    dsimp only [v]
    simp only [sum_inner, inner_sum, J.inner, h, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  change ‖v‖ ^ 2 = _
  rw [norm_sq_eq_re_inner (𝕜 := ℂ) v, hInner]
  rw [RCLike.re_eq_complex_re, Complex.re_sum]
  exact Finset.sum_congr rfl (fun j _ => (norm_sq_eq_re_inner (𝕜 := ℂ) (old j)).symm)

/-- The joined operator error is paid in the coherent old norm. The
normal pull on the new leg preserves the operator allowance, including
when the orientation list grows with the opening. -/
theorem coherentPair_sub_le {H K L : Hilbert} (J : Split H K L) {m : ℕ}
    (I : Iso (Dits m) K) (old : Fin m → H.E)
    (A B : (Dits m).E →L[ℂ] K.E) :
    ‖(∑ j, J.pair (old j) (A (ket j))) - (∑ j, J.pair (old j) (B (ket j)))‖ ≤
      ‖A - B‖ * Real.sqrt (∑ j, ‖old j‖ ^ 2) := by
  let D := (A - B).comp I.toContinuousLinearMap.adjoint
  let v := ∑ j : Fin m, J.pair (old j) (I (ket j))
  have hD : ‖D‖ ≤ ‖A - B‖ := by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    rw [ContinuousLinearMap.adjoint.norm_map]
    exact mul_le_of_le_one_right (norm_nonneg _) I.norm_toContinuousLinearMap_le
  have hI (j : Fin m) : I.toContinuousLinearMap.adjoint (I (ket j)) = ket j :=
    DFunLike.congr_fun I.adjoint_comp_self (ket j)
  have hu :
      (∑ j, J.pair (old j) (A (ket j))) - (∑ j, J.pair (old j) (B (ket j))) = J.right.pull D v := by
    rw [← Finset.sum_sub_distrib]
    dsimp only [v]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [J.second]
    change _ = J.pair (old j) ((A - B) (I.toContinuousLinearMap.adjoint (I (ket j))))
    rw [hI]
    exact ((pairWith (QG.Scalar.Records.swapLegs J) (old j)).map_sub _ _).symm
  have hv : ‖v‖ = Real.sqrt (∑ j, ‖old j‖ ^ 2) := by
    rw [← coherentPair_norm_sq J I old, Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)]
  rw [hu, ← hv]
  exact ((J.right.pull D).le_opNorm v).trans (mul_le_mul_of_nonneg_right
    ((pullNorm J.right.toOperation D).trans hD) (norm_nonneg _))

/-- The same estimate pays the count loss of the whole coherent
reached pair if the reference is inside the two native count windows. -/
theorem coherentPair_cutoff_le {c : Constants} (x : Realized c) (H : Harmonics)
    (s : IdleLaw.Setting) {m : ℕ} (I : Iso (Dits m) x.H) (old : Fin m → x.H.E)
    (A B : (Dits m).E →L[ℂ] x.H.E) {Nold Nnew cap : ℕ} (hcap : Nold + Nnew ≤ cap)
    (hold : ∀ j, finiteCount x Nold (old j)) (hnew : ∀ j, finiteCount x Nnew (B (ket j))) :
    let J := openingWaveCombine x H s
    let u := ∑ j, J.joint.pair (old j) (A (ket j))
    ‖u - nativeJointCutoff x H s cap u‖ ≤ ‖A - B‖ * Real.sqrt (∑ j, ‖old j‖ ^ 2) := by
  let J := openingWaveCombine x H s
  let ref := ∑ j, J.joint.pair (old j) (B (ket j))
  have hRef : nativeJointCutoff x H s cap ref = ref := by
    dsimp only [ref]
    rw [map_sum]
    exact Finset.sum_congr rfl (fun j _ => nativeJointCutoff_pair_of_finiteCount x H s hcap (hold j) (hnew j))
  exact (nativeJointCutoff_error_le x H s cap hRef).trans (coherentPair_sub_le J.joint I old A B)

end QG.Scalar.Evaporation.ClockJoinCoherentDeparture
