import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingFibreEmbedding
import QG.Scalar.BlackHoles.Records.Memory.Triangle

/-! The correcting isometry acts on the original split, with its
residual factor retained. -/

noncomputable section

open scoped InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Recognition QG.Witness QG.Scalar.Records
open private isometryOfGram_exists from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingFibreEmbedding

set_option autoImplicit false

variable {H A R L W B K : Hilbert}

theorem station_inclusion_pull (V : Iso H A) (T : Op A) :
    (inclusionChannel V).pull T = isometry V T := by
  simp only [inclusionChannel, twoBranch, add_apply, sandwichZero, add_zero]
  rfl

private theorem station_identity_isChannel : IsChannel (identityOp R) := by
  let I : Iso R R := LinearIsometry.id
  refine ⟨inclusionChannel I, fun T => ?_⟩
  rw [station_inclusion_pull]
  apply ContinuousLinearMap.ext
  intro u
  change T u = I.toContinuousLinearMap.adjoint (T u)
  exact (adjointIso I _).symm

theorem station_product_isometry (pre : Split H R L) (post : Split A R W) (V : Iso H A) :
    ∃ D : Iso L W, ProductAction pre post (isometry V) (identityOp R) (isometry D) := by
  obtain ⟨D, hD⟩ := isometryOfGram_exists
    (fun p : H.E × R.E => post.pair (V p.1) p.2) (pairTotal pre) (Matrix.ext fun p q => by
      simp only [Matrix.gram_apply, pre.inner, post.inner, V.inner_map_map])
  have hp (x : H.E) (y : R.E) : D (pre.pair x y) = post.pair (V x) y := hD (x,y)
  have hadj (x : A.E) (y : R.E) :
      D.toContinuousLinearMap.adjoint (post.pair x y) = pre.pair (V.toContinuousLinearMap.adjoint x) y := by
    apply eqByTotal (pairTotal pre)
    rintro ⟨u,v⟩
    change ⟪pre.pair u v, D.toContinuousLinearMap.adjoint (post.pair x y)⟫_ℂ =
      ⟪pre.pair u v, pre.pair (V.toContinuousLinearMap.adjoint x) y⟫_ℂ
    rw [ContinuousLinearMap.adjoint_inner_right]
    change ⟪D (pre.pair u v), post.pair x y⟫_ℂ = _
    rw [hp, post.inner, pre.inner, ContinuousLinearMap.adjoint_inner_right]
    rfl
  refine ⟨D, ⟨inclusionChannel V, fun T => (station_inclusion_pull V T).symm⟩,
    station_identity_isChannel, ⟨inclusionChannel D, fun T => (station_inclusion_pull D T).symm⟩, ?_⟩
  intro X Y
  apply onTotal (pairTotal pre)
  rintro ⟨u,v⟩
  change D.toContinuousLinearMap.adjoint
    ((post.left.pull X * post.right.pull Y) (D (pre.pair u v))) =
      (pre.left.pull (isometry V X) * pre.right.pull Y) (pre.pair u v)
  rw [hp, mul_apply_eq_comp, post.second, post.first, hadj, mul_apply_eq_comp,
    pre.second, pre.first]
  rfl

private theorem station_split_left_mul (J : Split H R L) (X Y : Op H) :
    J.left.pull (X * Y) = J.left.pull X * J.left.pull Y := by
  apply onTotal (pairTotal J)
  rintro ⟨u,v⟩
  simp only [mul_apply_eq_comp, J.first]

theorem station_regroup (code : Split H K A) (post : Split A R W) (retained : Split K R B) :
    ∃ S : Split H B W, ∀ X Y Z,
      S.left.pull X * S.right.pull (retained.left.pull Y * retained.right.pull Z) =
      post.left.pull (code.left.pull X * code.right.pull Y) * post.right.pull Z := by
  obtain ⟨S, _, hX, hY, hZ⟩ := reassociateSplit_exists code post retained
  refine ⟨S, fun X Y Z => ?_⟩
  have hMul : S.right.pull (retained.left.pull Y * retained.right.pull Z) =
      S.right.pull (retained.left.pull Y) * S.right.pull (retained.right.pull Z) :=
    station_split_left_mul (swapLegs S) _ _
  rw [hMul, hX, hY, hZ, ← mul_assoc, station_split_left_mul]

end QG.Scalar.Measurements.Stations
