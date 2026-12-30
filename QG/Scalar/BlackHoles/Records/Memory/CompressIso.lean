import QG.Witness.Split

noncomputable section
open scoped InnerProductSpace

namespace QG.Scalar.Records
open QG.ScalarModel QG.Witness QG.Recognition Finsupp

variable {H K K' L M N : Hilbert}

private theorem split_left_inclusion (J : Split K L M) (D : Split K' L N) (U : Iso K' K) :
    ∃ S : Iso N M, ∀ x y, S (D.pair x y) = J.pair (U x) y := by
  let u (p : K'.E × L.E) := D.pair p.1 p.2
  let v (p : K'.E × L.E) := J.pair (U p.1) p.2
  have hg : Matrix.gram ℂ v = Matrix.gram ℂ u := by
    ext p q
    rw [Matrix.gram_apply, Matrix.gram_apply]
    change ⟪J.pair (U p.1) p.2, J.pair (U q.1) q.2⟫_ℂ = ⟪D.pair p.1 p.2, D.pair q.1 q.2⟫_ℂ
    rw [J.inner, D.inner, U.inner_map_map]
  let S := (linearCombination ℂ v).extendOfIsometry (pairTotal D) (QG.Registration.combination_norm hg)
  refine ⟨S, fun x y => ?_⟩
  have he := LinearMap.extendOfIsometry_eq (linearCombination ℂ v) (pairTotal D)
    (QG.Registration.combination_norm hg) (single (x, y) 1)
  simpa only [linearCombination_single, one_smul] using he

/-- Compress an encoding supported in the range of the record isometry, preserving both leg pulls. -/
theorem compress_supported_isometry (J : Split K L M) (V : Iso H M) (U : Iso K' K)
    (h : ∀ x, J.left.pull (projector U) (V x) = V x) :
    ∃ (N : Hilbert) (D : Split K' L N) (W : Iso H N),
      (∀ T, isometry V (J.left.pull T) = isometry W (D.left.pull (isometry U T))) ∧
      (∀ Y, isometry V (J.right.pull Y) = isometry W (D.right.pull Y)) := by
  obtain ⟨N, ⟨D⟩⟩ := hasSplit K' L
  obtain ⟨S, hS⟩ := split_left_inclusion J D U
  have hSadj (x : K.E) (y : L.E) :
      S.toContinuousLinearMap.adjoint (J.pair x y) = D.pair (U.toContinuousLinearMap.adjoint x) y := by
    apply eqByTotal (pairTotal D)
    rintro ⟨u, v⟩
    change ⟪D.pair u v, S.toContinuousLinearMap.adjoint (J.pair x y)⟫_ℂ =
      ⟪D.pair u v, D.pair (U.toContinuousLinearMap.adjoint x) y⟫_ℂ
    rw [ContinuousLinearMap.adjoint_inner_right]
    change ⟪S (D.pair u v), J.pair x y⟫_ℂ = _
    rw [hS, J.inner, D.inner, ContinuousLinearMap.adjoint_inner_right]
    rfl
  have hproj : projector S = J.left.pull (projector U) := by
    apply onTotal (pairTotal J)
    rintro ⟨x, y⟩
    change S (S.toContinuousLinearMap.adjoint (J.pair x y)) = J.left.pull (projector U) (J.pair x y)
    rw [hSadj, hS, J.first]
    rfl
  have hleft (T : Op K) : isometry S (J.left.pull T) = D.left.pull (isometry U T) := by
    apply onTotal (pairTotal D)
    rintro ⟨x, y⟩
    change S.toContinuousLinearMap.adjoint (J.left.pull T (S (D.pair x y))) =
      D.left.pull (isometry U T) (D.pair x y)
    rw [hS, J.first, hSadj, D.first]
    rfl
  have hright (Y : Op L) : isometry S (J.right.pull Y) = D.right.pull Y := by
    apply onTotal (pairTotal D)
    rintro ⟨x, y⟩
    change S.toContinuousLinearMap.adjoint (J.right.pull Y (S (D.pair x y))) =
      D.right.pull Y (D.pair x y)
    rw [hS, J.second, hSadj, D.second, adjointIso]
  let A := S.toContinuousLinearMap.adjoint.comp V.toContinuousLinearMap
  have hfactor (x : H.E) : S (A x) = V x := by
    change projector S (V x) = V x
    rw [hproj, h x]
  let W : Iso H N := {
    toLinearMap := A.toLinearMap
    norm_map' x := (S.norm_map (A x)).symm.trans ((congrArg norm (hfactor x)).trans (V.norm_map x)) }
  have hW (x : H.E) : S (W x) = V x := hfactor x
  have hpull (T : Op M) : isometry V T = isometry W (isometry S T) := by
    apply operatorDiag
    intro x
    change ⟪x, sandwich V.toContinuousLinearMap T x⟫_ℂ =
      ⟪x, sandwich W.toContinuousLinearMap (sandwich S.toContinuousLinearMap T) x⟫_ℂ
    rw [sandwichEntry, sandwichEntry, sandwichEntry]
    change ⟪V x, T (V x)⟫_ℂ = ⟪S (W x), T (S (W x))⟫_ℂ
    rw [hW]
  exact ⟨N, D, W, fun T => (hpull _).trans (congrArg (isometry W) (hleft T)),
    fun Y => (hpull _).trans (congrArg (isometry W) (hright Y))⟩

end QG.Scalar.Records
