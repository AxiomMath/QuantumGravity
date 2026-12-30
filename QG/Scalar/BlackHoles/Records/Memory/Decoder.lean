import QG.Scalar.BlackHoles.Records.Memory.Columns
import QG.Scalar.BlackHoles.Records.Memory.Inverse
import QG.Scalar.BlackHoles.Records.Memory.Purification
import QG.Scalar.BlackHoles.Records.Memory.Slices
import QG.Scalar.BlackHoles.Records.Memory.Stability

/-! Decoupling on the Bell input gives a trace-preserving decoder on the
retained leg. All output sectors participate, including the decoder fallback. -/

noncomputable section
open scoped InnerProductSpace Classical
namespace QG.Scalar.Records
open ScalarModel Witness Recognition

variable {α : Type} [Fintype α] {d : ℕ} {K L M N : Hilbert}

private def replySlices (S : Split (Dits d) (Register α) N) (τ : State (Register α))
    (j : α) : Between (Dits d) N :=
  pairWith S (rootColumn τ (EuclideanSpace.basisFun α ℂ) j)

private theorem reply_mass (S : Split (Dits d) (Register α) N) (τ : State (Register α))
    (x : (Dits d).E) : ∑ j, ‖replySlices S τ j x‖ ^ 2 = ‖x‖ ^ 2 := by
  let b := EuclideanSpace.basisFun α ℂ
  have he (j) : ‖replySlices S τ j x‖ ^ 2 = ‖x‖ ^ 2 * basisProb τ b j := by
    change ‖S.pair x (rootColumn τ b j)‖ ^ 2 = _
    rw [pairNorm, mul_pow, ← inner_self_eq_norm_sq (𝕜 := ℂ) (rootColumn τ b j),
      rootColumn_inner]
    rfl
  simp only [he, ← Finset.mul_sum, basisProb_sum, mul_one]

private theorem reply_gram [NeZero d] (S : Split (Dits d) (Register α) N)
    (τ : State (Register α)) {ω : Density (Idle (Register α) (Fin d))}
    (h : Applies (prepare (Dits d) τ) (bellDensity (Fin d)) ω) (i i' : Fin d) (j j' : α) :
    ⟪replySlices S τ j (ket i), replySlices S τ j' (ket i')⟫_ℂ =
      (Fintype.card (Fin d) : ℂ) * ω.read (outer
        (H := joint (Register α) (Fin d)) (K := joint (Register α) (Fin d))
        (choiBasis (Fin d) α (i,j)) (choiBasis (Fin d) α (i',j'))) := by
  let b := EuclideanSpace.basisFun α ℂ
  change ⟪S.pair (ket i) (rootColumn τ b j), S.pair (ket i') (rootColumn τ b j')⟫_ℂ = _
  rw [← choi_entry _ h, S.inner, rootColumn_inner, prepareReplacement]
  rw [smul_apply, one_apply_eq_self, inner_smul_right, mul_comm]
  rfl

private def liftSlices (U : Iso K M) (v : α → Between (Dits d) K) (j : α) :
    Between (Dits d) M := U.toContinuousLinearMap.comp (v j)

private theorem lift_mass (U : Iso K M) (v : α → Between (Dits d) K)
    (hv : ∀ x, ∑ j, ‖v j x‖ ^ 2 = ‖x‖ ^ 2) (x) :
    ∑ j, ‖liftSlices U v j x‖ ^ 2 = ‖x‖ ^ 2 := by
  change (∑ j, ‖U (v j x)‖ ^ 2) = _
  simp only [U.norm_map, hv]

private theorem recover_reply (S : Split (Dits d) (Register α) N) (τ : State (Register α))
    (W : Iso N M) (r : State N) (T : Op (Dits d)) :
    (columnChannel (liftSlices W (replySlices S τ)) (lift_mass W _ (reply_mass S τ))).pull
      ((inverseChannel W r).pull (S.left.pull T)) = T := by
  apply operatorDiag
  intro x
  rw [column_read]
  let b := EuclideanSpace.basisFun α ℂ
  have he (j : α) :
      ⟪liftSlices W (replySlices S τ) j x, (inverseChannel W r).pull (S.left.pull T)
        (liftSlices W (replySlices S τ) j x)⟫_ℂ =
      ⟪x,T x⟫_ℂ * τ.read (mu j j) := by
    let z := rootColumn τ b j
    change ⟪W (S.pair x z), (inverseChannel W r).pull (S.left.pull T) (W (S.pair x z))⟫_ℂ = _
    rw [inverseChannel_on_range, W.inner_map_map, S.first, S.inner, rootColumn_inner]
    rfl
  have hsum : (∑ j : α, mu j j) = 1 := by
    apply ContinuousLinearMap.ext
    intro v
    simpa only [sum_apply, mu, outer, InnerProductSpace.rankOne_apply, ket,
      one_apply_eq_self] using b.sum_repr' v
  have ht : (∑ j, τ.read (mu j j)) = 1 := by
    change (∑ j, readFunctional τ (mu j j)) = _
    rw [← map_sum, hsum]
    exact readOne τ
  simp only [he, ← Finset.mul_sum, ht, mul_one]

private theorem lift_read (J : Split K (Register α) L) (V : Iso (Dits d) L)
    (U : Iso K M) (T : Op M) :
    (columnChannel (liftSlices U (slice J V)) (lift_mass U _ (slice_mass J V))).pull T =
      (process J.left V).pull (isometry U T) := by
  apply operatorDiag
  intro x
  rw [column_read, slice_read]
  exact Finset.sum_congr rfl fun j _ =>
    (sandwichEntry U.toContinuousLinearMap T (slice J V j x) (slice J V j x)).symm

/-- The complementary output is tested only on the normalized Bell state.
The decoder is independent of the input and of the idle. -/
theorem finiteDecode [NeZero d] [FiniteDimensional ℂ K.E]
    (J : Split K (Register α) L) (V : Iso (Dits d) L) (τ : State (Register α))
    {σ ω : Density (Idle (Register α) (Fin d))}
    (hσ : Applies (process J.right V) (bellDensity (Fin d)) σ)
    (hω : Applies (prepare (Dits d) τ) (bellDensity (Fin d)) ω)
    (promise : Set (State (Dits d))) :
    CanDecode (isometry V ∘ J.left.pull) (2 * Real.sqrt (d * predual σ ω)) promise := by
  let N := Register (Fin d × α)
  let S : Split (Dits d) (Register α) N := registerSplit (Equiv.refl _)
  let := choi_finite (Fin d) α
  let x (p : Fin d × α) := slice J V p.2 (ket p.1)
  let y (p : Fin d × α) := replySlices S τ p.2 (ket p.1)
  have hd : 0 < (Fintype.card (Fin d) : ℝ) := by exact_mod_cast Fintype.card_pos
  obtain ⟨M,U,W,_,huw⟩ := align_of_read (H := joint (Register α) (Fin d)) (K := K) (L := N)
    σ ω (choiBasis (Fin d) α) x y hd
    (fun i j => by simpa only [Complex.ofReal_natCast] using slice_gram J V hσ i.1 j.1 i.2 j.2)
    (fun i j => by simpa only [Complex.ofReal_natCast] using reply_gram S τ hω i.1 j.1 i.2 j.2)
  let v := liftSlices U (slice J V)
  let w := liftSlices W (replySlices S τ)
  have hv := lift_mass U _ (slice_mass J V)
  have hw := lift_mass W _ (reply_mass S τ)
  obtain ⟨r,_⟩ := channelState (columnChannel _ (reply_mass S τ)) (stateAt (0 : Fin d))
  let D := postChannel (inverseChannel W r) S.left
  let F := process D U
  refine ⟨⟨process J.left V, fun _ => rfl⟩, F, postChannel (columnChannel v hv) D,
    postChannel (columnChannel w hw) D, fun T => ?_, ?_⟩
  · exact ⟨(lift_read J V U (D.pull T)).symm, (recover_reply S τ W r T).symm⟩
  · apply (completeError_post _ _ _ _).trans
    apply (column_distance v w hv hw promise).trans
    apply mul_le_mul_of_nonneg_left _ zero_le_two
    apply Real.sqrt_le_sqrt
    rw [Fintype.sum_prod_type, Fintype.card_fin] at huw
    exact huw

end QG.Scalar.Records
