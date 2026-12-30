import QG.Scalar.BlackHoles.Records.Memory.FiniteDilation
import QG.Scalar.BlackHoles.Records.Memory.Schmidt

/-! A rank-one band test controls a finite dilation in operator norm. -/

noncomputable section
open scoped Classical InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Witness QG.Recognition QG.Scalar.Records

set_option autoImplicit false

private theorem splitSliceEntry {H M W : Hilbert} (J : Split H M W)
    (V : Iso H W) (x u : H.E) :
    ⟪V x, J.left.pull (outer x u) (V u)⟫_ℂ =
      ⟪schmidtSlice J (V x) x, schmidtSlice J (V u) u⟫_ℂ := by
  have hOuter : J.left.pull (outer x u) =
      (pairWith (swapLegs J) x).comp (pairWith (swapLegs J) u).adjoint :=
    right_outer (swapLegs J) x u
  rw [hOuter, ContinuousLinearMap.comp_apply]
  exact (ContinuousLinearMap.adjoint_inner_left (pairWith (swapLegs J) x) _ _).symm

private theorem pairWithNormLe {H M W : Hilbert} (J : Split H M W) (z : M.E) :
    ‖pairWith J z‖ ≤ ‖z‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  change ‖J.pair x z‖ ≤ ‖z‖ * ‖x‖
  rw [pairNorm, mul_comm]

/-- The uniform rank-one test supplies a finite dilation within `√(2ε)` of a product column. -/
theorem stationBandDilation {α : Type} [Fintype α] [Nonempty α]
    (A : Channel (Register α) (Register α)) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ x u : (Register α).E, ‖x‖ = 1 → ‖u‖ = 1 →
      ‖⟪x,A.pull (outer x u) u⟫_ℂ - 1‖ ≤ ε) :
    ∃ (n : ℕ) (V : Iso (Register α) (Register (α × Fin n))) (z : (Dits n).E),
      let J := registerSplit (Equiv.refl (α × Fin n))
      (∀ X, A.pull X = isometry V (J.left.pull X)) ∧
      ‖pairWith J z‖ ≤ 1 ∧ ‖V.toContinuousLinearMap - pairWith J z‖ ≤ Real.sqrt (2*ε) := by
  obtain ⟨n, M, B, W, hW⟩ := finite_channel_isometry A
  let e := Equiv.refl (α × Fin n)
  let J := registerSplit e
  obtain ⟨U, hU⟩ := totalEquiv (ket_total (α × Fin n)) (pair_ket_total e B) (by
    ext i j
    rw [Matrix.gram_apply, Matrix.gram_apply, B.inner, ket_inner, ket_inner, ket_inner]
    rw [← e.injective.eq_iff (a := i) (b := j), Prod.ext_iff]
    by_cases hij : (e i).1 = (e j).1 <;> simp [hij])
  let V : Iso (Register α) (Register (α × Fin n)) := U.symm.toLinearIsometry.comp W
  have hV (x : (Register α).E) : U (V x) = W x := U.apply_symm_apply _
  have hLeft (X : Op (Register α)) :
      J.left.pull X = sandwich U.toLinearIsometry.toContinuousLinearMap (B.left.pull X) := by
    apply op_ext_ket (ι := α × Fin n)
    intro i j
    change ⟪ket i, (registerSplit e).left.pull X (ket j)⟫_ℂ = _
    rw [registerSplit_entry, sandwichEntry]
    change _ = ⟪U (ket i), B.left.pull X (U (ket j))⟫_ℂ
    rw [hU i, hU j, B.first, B.inner, ket_inner, mul_ite, mul_one, mul_zero]
  have hPull (X : Op (Register α)) : A.pull X = isometry V (J.left.pull X) := by
    rw [hW X, hLeft X]
    apply operatorDiag
    intro x
    change ⟪x, sandwich W.toContinuousLinearMap (B.left.pull X) x⟫_ℂ =
      ⟪x, sandwich V.toContinuousLinearMap
        (sandwich U.toLinearIsometry.toContinuousLinearMap (B.left.pull X)) x⟫_ℂ
    rw [sandwichEntry, sandwichEntry]
    change _ = ⟪V x, sandwich U.toLinearIsometry.toContinuousLinearMap (B.left.pull X) (V x)⟫_ℂ
    rw [sandwichEntry]
    change ⟪W x, B.left.pull X (W x)⟫_ℂ = ⟪U (V x), B.left.pull X (U (V x))⟫_ℂ
    rw [hV]
  let i₀ : α := Classical.choice ‹Nonempty α›
  let u : (Register α).E := ket i₀
  have hu : ‖u‖ = 1 := (EuclideanSpace.basisFun α ℂ).norm_eq_one i₀
  let z := schmidtSlice J (V u) u
  have hz : ‖z‖ ≤ 1 := by
    unfold z schmidtSlice
    refine ((pairWith (swapLegs J) u).adjoint.le_opNorm (V u)).trans ?_
    rw [ContinuousLinearMap.adjoint.norm_map, V.norm_map, hu, mul_one]
    exact (pairWithNormLe _ _).trans_eq hu
  refine ⟨n, V, z, hPull, (pairWithNormLe J z).trans hz, ?_⟩
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (Real.sqrt_nonneg _)
  intro x hx
  have hEntry : ⟪x, A.pull (outer x u) u⟫_ℂ = ⟪V x, J.pair x z⟫_ℂ := by
    rw [hPull]
    change ⟪x, sandwich V.toContinuousLinearMap (J.left.pull (outer x u)) u⟫_ℂ = _
    rw [sandwichEntry]
    change ⟪V x, J.left.pull (outer x u) (V u)⟫_ℂ = _
    rw [splitSliceEntry J V]
    exact ContinuousLinearMap.adjoint_inner_left (pairWith (swapLegs J) x) z (V x)
  have hRe : 1 - ε ≤ (⟪V x, J.pair x z⟫_ℂ).re := by
    have he := h x u hx hu
    rw [hEntry, norm_sub_rev] at he
    have hre := (Complex.re_le_norm (1 - ⟪V x, J.pair x z⟫_ℂ)).trans he
    rw [Complex.sub_re, Complex.one_re] at hre
    linarith
  have hzsq : ‖z‖ ^ 2 ≤ 1 := by
    simpa only [one_pow] using (pow_le_pow_left₀ (norm_nonneg z) hz 2)
  change ‖V x - J.pair x z‖ ≤ Real.sqrt (2 * ε)
  apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt (by positivity), norm_sub_sq (𝕜 := ℂ), RCLike.re_to_complex,
    V.norm_map, pairNorm, hx, one_mul]
  linarith

end QG.Scalar.Measurements.Stations
