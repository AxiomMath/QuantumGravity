import QG.Scalar.BlackHoles.Records.Memory.Algebra
import QG.Scalar.BlackHoles.Records.Memory.Processing
import QG.Witness.Dilation
import QG.Witness.MatrixEntries

/-! A swap comparison on a finite stack of columns. -/

noncomputable section

open QG.ScalarModel QG.Recognition QG.Witness QG.Scalar.Records
open scoped InnerProductSpace

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- The channel from the first stack has exact access in the generated algebra.
Its matrix-entry error is bounded by the two Hilbert norms of the stacked defects. -/
theorem stationSwapRows {H R : Hilbert} {ι : Type} [Fintype ι]
    (J : Split H H R) (M N : Algebra H) (U V : Unitary R R)
    (a b : ι → H.E) (ha : ∀ j, ‖a j‖ = 1) (hb : ∀ j, ‖b j‖ = 1)
    (P : ι → Op H) (hP : ∀ v, ∑ j, ‖P j v‖ ^ 2 = ‖v‖ ^ 2)
    (hU : ∀ T ∈ commutant (M ∪ (fun A : Op H => A.adjoint) '' M),
      Commute (unitaryOp U) (J.left.pull T) ∧ ∀ j, Commute T (P j))
    (hV : ∀ T ∈ N, Commute (unitaryOp V) (J.right.pull T) ∧ ∀ j, Commute T (P j)) :
    let err := fun u => Real.sqrt
      (∑ j, ‖U (J.pair (P j u) (a j)) - V (J.pair (b j) (P j u))‖ ^ 2)
    ∃ F : Channel H H, Accessible (generated M) F.pull ∧
      ∀ (u v : H.E), ‖u‖ = 1 → ‖v‖ = 1 → ∀ T ∈ N, ‖T‖ ≤ 1 →
        ‖⟪u, (F.pull T - T) v⟫_ℂ‖ ≤ err u + err v := by
  intro err
  let X (j : ι) : Between H R := (unitaryOp U).comp ((pairWith J (a j)).comp (P j))
  let Y (j : ι) : Between H R :=
    (unitaryOp V).comp ((pairWith (swapLegs J) (b j)).comp (P j))
  have hMassX (v : H.E) : (∑ j, ‖X j v‖ ^ 2) = ‖v‖ ^ 2 := by
    have h (j : ι) : ‖X j v‖ = ‖P j v‖ := by
      change ‖U (J.pair (P j v) (a j))‖ = _
      rw [U.norm_map, pairNorm, ha j, mul_one]
    simpa only [h] using hP v
  have hMassY (v : H.E) : (∑ j, ‖Y j v‖ ^ 2) = ‖v‖ ^ 2 := by
    have h (j : ι) : ‖Y j v‖ = ‖P j v‖ := by
      change ‖V (J.pair (b j) (P j v))‖ = _
      rw [V.norm_map, pairNorm, hb j, one_mul]
    simpa only [h] using hP v
  let S (C : ι → Between H R) (hC : ∀ v, ∑ j, ‖C j v‖ ^ 2 = ‖v‖ ^ 2) :=
    stack C (fun _ => Summable.of_finite) (fun v => by rw [tsum_fintype, hC v])
  let W := S X hMassX
  let Z := S Y hMassY
  have hSquares (x : Idle R ι) : ‖x‖ ^ 2 = ∑ j, ‖x j‖ ^ 2 := by
    simpa only [tsum_fintype] using (idleSquare x).tsum_eq.symm
  have hIso (C : ι → Between H R) (hC : ∀ v, ∑ j, ‖C j v‖ ^ 2 = ‖v‖ ^ 2)
      (v : H.E) : ‖S C hC v‖ = ‖v‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [hSquares]
    exact hC v
  have hW (v : H.E) (j : ι) : W v j = U (J.pair (P j v) (a j)) := rfl
  have hZ (v : H.E) (j : ι) : Z v j = V (J.pair (b j) (P j v)) := rfl
  have hErr (v : H.E) : ‖W v - Z v‖ = err v := by
    rw [← Real.sqrt_sq (norm_nonneg (W v - Z v)), hSquares]
    simp only [err, lp.coeFn_sub, Pi.sub_apply, hW, hZ]
  let D : Channel H R :=
    { toOperation := dilation W (stackBound X _ _)
      total := by
        apply operatorDiag
        intro v
        change ⟪v, dilatedPull W (1 : Op R) v⟫_ℂ = ⟪v, v⟫_ℂ
        have he := (dilatedPair W (1 : Op R) v v).unique
          (lp.hasSum_inner (𝕜 := ℂ) (W v) (W v))
        rw [he, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, hIso X hMassX] }
  let F := postChannel D J.right
  let K := commutant (M ∪ (fun A : Op H => A.adjoint) '' M)
  have hIntertwine (Q : Op H) (hQ : Q ∈ K) (x : H.E) (j : ι) :
      J.left.pull Q (W x j) = W (Q x) j := by
    have he := DFunLike.congr_fun (hU Q hQ).1.eq (J.pair (P j x) (a j))
    have hp := DFunLike.congr_fun ((hU Q hQ).2 j).eq x
    change Q (P j x) = P j (Q x) at hp
    change U (J.left.pull Q (J.pair (P j x) (a j))) =
      J.left.pull Q (U (J.pair (P j x) (a j))) at he
    rw [J.first, hp] at he
    simpa only [hW] using he.symm
  have hRead (T : Op H) (u v : H.E) :
      ⟪u, F.pull T v⟫_ℂ = ⟪W u, amplify ι (J.right.pull T) (W v)⟫_ℂ :=
    ContinuousLinearMap.adjoint_inner_right W u _
  have hReadSum (T : Op H) (u v : H.E) :
      ⟪u, F.pull T v⟫_ℂ = ∑ j, ⟪W u j, J.right.pull T (W v j)⟫_ℂ := by
    change ⟪u, dilatedPull W (J.right.pull T) v⟫_ℂ = _
    simpa only [tsum_fintype] using (dilatedPair W (J.right.pull T) u v).tsum_eq.symm
  refine ⟨F, ?_, ?_⟩
  · intro T Q hQ
    have hAdj : Q.adjoint ∈ K := by
      intro X hX
      have hXadj : X.adjoint ∈ M ∪ (fun A : Op H => A.adjoint) '' M := by
        rcases hX with hX | ⟨Y, hY, rfl⟩
        · exact Or.inr ⟨X, hX, rfl⟩
        · exact Or.inl (by simpa only [ContinuousLinearMap.adjoint_adjoint] using hY)
      simpa only [ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.adjoint_adjoint] using (hQ X.adjoint hXadj).star_star
    apply ContinuousLinearMap.ext
    intro x
    apply ext_inner_left ℂ
    intro y
    change ⟪y, F.pull T (Q x)⟫_ℂ = ⟪y, Q (F.pull T x)⟫_ℂ
    rw [← ContinuousLinearMap.adjoint_inner_left Q, hReadSum, hReadSum]
    apply Finset.sum_congr rfl
    intro j _
    rw [← hIntertwine Q hQ, ← hIntertwine Q.adjoint hAdj, pullAdjoint J.left.toOperation,
      ContinuousLinearMap.adjoint_inner_left]
    exact congrArg (fun z : R.E => ⟪W y j, z⟫_ℂ)
      (DFunLike.congr_fun (split_commute J Q T).symm.eq (W x j))
  · intro u v hu hv T hT hNorm
    let B := amplify ι (J.right.pull T)
    have hInter : B (Z v) = Z (T v) := by
      apply lp.ext
      funext j
      change J.right.pull T (Z v j) = Z (T v) j
      have he := DFunLike.congr_fun (hV T hT).1.eq (J.pair (b j) (P j v))
      have hp := DFunLike.congr_fun ((hV T hT).2 j).eq v
      change T (P j v) = P j (T v) at hp
      change V (J.right.pull T (J.pair (b j) (P j v))) =
        J.right.pull T (V (J.pair (b j) (P j v))) at he
      rw [J.second, hp] at he
      simpa only [hZ] using he.symm
    have hTarget : ⟪Z u, B (Z v)⟫_ℂ = ⟪u, T v⟫_ℂ := by
      rw [hInter]
      let I : Iso H (joint R ι) := ⟨Z.toLinearMap, hIso Y hMassY⟩
      exact I.inner_map_map _ _
    have hB (z : Idle R ι) : ‖B z‖ ≤ ‖z‖ :=
      (B.le_of_opNorm_le ((amplifyBound ι _).trans
        ((pullNorm J.right.toOperation T).trans hNorm)) z).trans_eq (one_mul _)
    have hWv : ‖W v‖ = 1 := (hIso X hMassX v).trans hv
    have hZu : ‖Z u‖ = 1 := (hIso Y hMassY u).trans hu
    rw [sub_apply, inner_sub_right, hRead, ← hTarget, ← hErr u, ← hErr v]
    change ‖⟪W u, B (W v)⟫_ℂ - ⟪Z u, B (Z v)⟫_ℂ‖ ≤ ‖W u - Z u‖ + ‖W v - Z v‖
    refine (norm_sub_le_norm_sub_add_norm_sub _ ⟪Z u, B (W v)⟫_ℂ _).trans (add_le_add ?_ ?_)
    · rw [← inner_sub_left]
      exact (norm_inner_le_norm _ _).trans
        (mul_le_of_le_one_right (norm_nonneg _) ((hB (W v)).trans_eq hWv))
    · rw [← inner_sub_right, ← map_sub]
      exact (norm_inner_le_norm _ _).trans (by rw [hZu, one_mul]; exact hB _)

end QG.Scalar.Measurements.Stations
