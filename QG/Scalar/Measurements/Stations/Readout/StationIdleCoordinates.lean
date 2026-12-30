import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateReferenceCompression

/-! A countable purification and product-test extensionality with a finite left leg. -/

noncomputable section
open scoped Classical ENNReal InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Witness QG.Recognition QG.Scalar.Records
open QG.Scalar.Laboratory.ReferenceCompression
open private coordinates_exists amplify_tensor from QG.Scalar.BlackHoles.Binding.Receipts.TrainJointRead

set_option autoImplicit false

/-- The square presentation of a normal state gives a unit vector on a
split with a countable scalar ancilla. -/
theorem station_countablePurification {A : Hilbert} (ρ : State A) :
    ∃ (W : Hilbert) (J : Split A (joint (.mk ℂ) ℕ) W) (v : W.E),
      ‖v‖ = 1 ∧ ∀ T : Op A, ev v (J.left.pull T) = ρ.read T := by
  let N : Hilbert := joint (.mk ℂ) ℕ
  let b : HilbertBasis ℕ ℂ N.E := HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ _)
  obtain ⟨W, ⟨J⟩⟩ := hasSplit A N
  obtain ⟨U, hU⟩ := coordinates_exists J b
  let a : (joint A ℕ).E := ⟨ρ.vec,
    (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mpr (by
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using ρ.trace_one.summable)⟩
  have ha : ‖a‖ = 1 := by
    have h := (idleSquare a).unique ρ.trace_one
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (h.trans (one_pow 2).symm)
  let v := U.symm a
  refine ⟨W, J, v, (U.symm.norm_map a).trans ha, fun T => ?_⟩
  have hT : U.toLinearIsometry.toContinuousLinearMap.comp (J.left.pull T) =
      (amplify ℕ T).comp U.toLinearIsometry.toContinuousLinearMap := by
    apply onTotal (pairTotal J)
    rintro ⟨x, y⟩
    change U (J.left.pull T (J.pair x y)) = amplify ℕ T (U (J.pair x y))
    rw [J.first, hU, hU, amplify_tensor]
  have hvT : U (J.left.pull T v) = amplify ℕ T a := by
    have h := congrArg (fun F : Between W (joint A ℕ) => F v) hT
    change U (J.left.pull T v) = amplify ℕ T (U (U.symm a)) at h
    simpa only [U.apply_symm_apply] using h
  rw [ev, ← U.inner_map_map, hvT, show U v = a from U.apply_symm_apply a, lp.inner_eq_tsum]
  rfl

/-- Agreement on product tests implies agreement on all tests when the left
leg is finite-dimensional, including when the right leg is infinite. -/
theorem station_finiteLeftTestExt {H R A : Hilbert} [FiniteDimensional ℂ H.E]
    (J : Split H R A) {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f g : Op A →L[ℂ] E)
    (h : ∀ P Q, f (J.left.pull P * J.right.pull Q) = g (J.left.pull P * J.right.pull Q))
    (B : Op A) : f B = g B := by
  rw [finite_test_expansion (swapLegs J) (stdOrthonormalBasis ℂ H.E) B]
  simp only [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  change f (J.right.pull _ * J.left.pull _) = g (J.right.pull _ * J.left.pull _)
  rw [← (split_commute J _ _).eq]
  apply h

end QG.Scalar.Measurements.Stations
