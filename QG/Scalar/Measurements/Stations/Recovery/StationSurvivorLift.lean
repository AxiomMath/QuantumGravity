import QG.Scalar.Measurements.Stations.Recovery.StationSurvivorIso

/-! Lift the occupation reader with identity action on the full residual
factor, then expose its logical marginal. -/

noncomputable section
open scoped Classical InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Shares QG.Recognition QG.Witness QG.Scalar.Records
open QG.Canonical.StationRows

set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {N : ℕ} {k : Scale N} {Q : Mask} {C : Encoder} {R H : Hilbert}

structure SurvivorLift (D : SurvivorRead C k Q)
    (input : Split (SurvivorNumber k Q) R H) where
  carrier : Hilbert
  output : Split D.carrier R carrier
  retained : Hilbert
  spectators : Split (SurvivorSyndrome k Q) R retained
  logical : Split (Logical k) retained carrier
  read : Iso H carrier
  acts : ProductAction input output (isometry D.read) (identityOp R) (isometry read)
  left_pull : ∀ X, logical.left.pull X = output.left.pull (D.split.left.pull X)
  right_pull : ∀ Y Z, logical.right.pull (spectators.left.pull Y * spectators.right.pull Z) =
    output.left.pull (D.split.right.pull Y) * output.right.pull Z

theorem survivorLift_exists (D : SurvivorRead C k Q) (input : Split (SurvivorNumber k Q) R H) :
    Nonempty (SurvivorLift D input) := by
  obtain ⟨W, ⟨post⟩⟩ := hasSplit D.carrier R
  obtain ⟨S, ⟨ret⟩⟩ := hasSplit (SurvivorSyndrome k Q) R
  obtain ⟨J, _, hX, hY, hZ⟩ := reassociateSplit_exists D.split post ret
  obtain ⟨V, hV⟩ := station_product_isometry input post D.read
  have hRight (Y : Op (SurvivorSyndrome k Q)) (Z : Op R) :
      J.right.pull (ret.left.pull Y * ret.right.pull Z) =
        post.left.pull (D.split.right.pull Y) * post.right.pull Z := by
    have hMul (A B : Op S) : J.right.pull (A * B) = J.right.pull A * J.right.pull B := by
      apply onTotal (pairTotal J)
      rintro ⟨u,v⟩
      simp only [mul_apply_eq_comp, J.second]
    rw [hMul, hY, hZ]
  exact ⟨⟨W, post, S, ret, J, V, hV, hX, hRight⟩⟩

def SurvivorLift.channel {D : SurvivorRead C k Q} {input : Split (SurvivorNumber k Q) R H}
    (V : SurvivorLift D input) : Channel H (Logical k) :=
  postChannel (inclusionChannel V.read) V.logical.left

theorem SurvivorLift.channel_pull {D : SurvivorRead C k Q}
    {input : Split (SurvivorNumber k Q) R H} (V : SurvivorLift D input) (X : Op (Logical k)) :
    V.channel.pull X = input.left.pull (isometry D.read (D.split.left.pull X)) := by
  rw [SurvivorLift.channel, postChannel_pull, station_inclusion_pull, V.left_pull]
  have h := V.acts.2.2.2 (D.split.left.pull X) 1
  simpa only [Channel.total, identityOp, id_eq, mul_one] using h

theorem SurvivorLift.keeps {D : SurvivorRead C k Q} {input : Split (SurvivorNumber k Q) R H}
    (V : SurvivorLift D input) (Y : Op R) :
    isometry V.read (V.logical.right.pull (V.spectators.right.pull Y)) = input.right.pull Y := by
  have h := V.right_pull (1 : Op (SurvivorSyndrome k Q)) Y
  simp only [Channel.total, one_mul] at h
  rw [h]
  have hprod := V.acts.2.2.2 (1 : Op D.carrier) Y
  have hunit : isometry D.read (1 : Op D.carrier) = 1 := by
    rw [← station_inclusion_pull, Channel.total]
  simpa only [Channel.total, hunit, identityOp, id_eq, one_mul] using hprod

theorem SurvivorLift.normalized_entry {D : SurvivorRead C k Q}
    {input : Split (SurvivorNumber k Q) R H} (V : SurvivorLift D input)
    (v : R.E) (hv : ‖v‖ = 1)
    (i i' : k.Places → Shares.String k.s) (m m' : Missing k Q) (X : Op (Logical k)) :
    ⟪input.pair (survivorNumberCol C Q i m) v,
      V.channel.pull X (input.pair (survivorNumberCol C Q i' m') v)⟫_ℂ =
      if m = m' then ⟪ket i, X (ket i')⟫_ℂ else 0 := by
  rw [V.channel_pull, input.first, input.inner]
  have hnorm : ⟪v,v⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hv]; norm_num
  rw [hnorm, mul_one]
  change ⟪survivorNumberCol C Q i m, D.read.toContinuousLinearMap.adjoint
    (D.split.left.pull X (D.read (survivorNumberCol C Q i' m')))⟫_ℂ = _
  rw [ContinuousLinearMap.adjoint_inner_right]
  change ⟪D.read (survivorNumberCol C Q i m),
    D.split.left.pull X (D.read (survivorNumberCol C Q i' m'))⟫_ℂ = _
  rw [D.good, D.good, D.split.first, D.split.inner, survivorSyndromeKet_inner]
  split <;> simp

end QG.Scalar.Measurements.Stations
