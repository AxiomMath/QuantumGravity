import QG.Scalar.Scattering.DatedPackets.DatedGapBlock

/-! The common momentum leg cut on the bounded gap block and its adjoint. -/

noncomputable section

open scoped InnerProductSpace

namespace QG.Scalar.Scattering

open ScalarModel Boson Recognition

open private config_total from QG.Boson.Removal.Extension
open private datedGap_cut_config from QG.Scalar.Scattering.DatedPackets.DatedGapBlock
open private clusterPowerLegCut clusterPowerLegCut_commute from QG.Scalar.Scattering.Clustering.ClusterPowerDense

/-- Commuting with the one-leg momentum cut passes from the active operator
to the full gap block and its adjoint. -/
theorem datedGap_intertwine {c : Constants} {x : Realized c} (p : Packets x)
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar) {R : ℝ} (hR : 0 ≤ R)
    (m : ℕ) (B : Op x.H) :
    let P := datedFlightLegCut S R
    (∀ v, P (B v) = B (P v)) →
      (∀ v, P (datedGapBlock S m B v) = datedGapBlock S m B (P v)) ∧
      (∀ v, P ((datedGapBlock S m B).adjoint v) = (datedGapBlock S m B).adjoint (P v)) := by
  intro P hB
  let K := datedGapBlock S m B
  let E (a : realFrameSpace) := S.expVec (configuration a)
  have hP : P.adjoint = P := (datedFlight_leg_cut p S hF hR).1
  have hMove (u v : x.H.E) : ⟪P u, v⟫_ℂ = ⟪u, P v⟫_ℂ := by
    simpa only [hP] using P.adjoint_inner_left v u
  have hPower (a a' : realFrameSpace) (ha : P (E a) = E a') (n : ℕ) :
      P (orderedPower S n a) = orderedPower S n a' := by
    change clusterPowerLegCut S R (orderedCount S n (E a)) = orderedCount S n (E a')
    rw [clusterPowerLegCut_commute]
    exact congrArg (orderedCount S n) ha
  have hCommute : P ∘L K = K ∘L P := by
    apply onTotal (config_total S)
    intro b
    apply eqByTotal (config_total S)
    intro a
    obtain ⟨a', _, _, _, ha, _⟩ := datedGap_cut_config p S hF R a
    obtain ⟨b', _, _, _, hb, _⟩ := datedGap_cut_config p S hF R b
    change P (E a) = E a' at ha
    change P (E b) = E b' at hb
    change ⟪E a, P (K (E b))⟫_ℂ = ⟪E a, K (P (E b))⟫_ℂ
    rw [← P.adjoint_inner_left, hP, ha, hb]
    change ⟪E a', orderedBlock S 2 1 B m (E b)⟫_ℂ = ⟪E a, orderedBlock S 2 1 B m (E b')⟫_ℂ
    rw [orderedBlock_pair, orderedBlock_pair, ← hPower a a' ha 2, ← hPower b b' hb 1,
      ← hPower a a' ha m, ← hPower b b' hb m,
      hMove (orderedPower S 2 a) (B (orderedPower S 1 b)), hB,
      hMove (orderedPower S m a) (orderedPower S m b)]
  have hAdj := congrArg (fun M : Op x.H => M.adjoint) hCommute
  rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp, hP] at hAdj
  exact ⟨fun v => DFunLike.congr_fun hCommute v, fun v => DFunLike.congr_fun hAdj.symm v⟩

private theorem datedGap_block_zero_op {H : Hilbert} (S : Sectors H) (B : Op H) :
    datedGapBlock S 0 B = orderedCount S 2 ∘L B ∘L orderedCount S 1 := by
  apply onTotal (config_total S)
  intro b
  apply eqByTotal (config_total S)
  intro a
  change ⟪S.expVec (configuration a), orderedBlock S 2 1 B 0 (S.expVec (configuration b))⟫_ℂ =
    ⟪S.expVec (configuration a), orderedCount S 2 (B (orderedPower S 1 b))⟫_ℂ
  rw [orderedBlock_pair, orderedPower_zero, orderedPower_zero, S.vac_unit, mul_one,
    ← (orderedCount S 2).adjoint_inner_left, orderedCount_adjoint]
  rfl

/-- With vacuum in the spectator factor, the block is the count-one to
count-two compression of the active operator. -/
theorem datedGap_block_zero {H : Hilbert} (S : Sectors H) (B : Op H) (v : H.E) :
    datedGapBlock S 0 B v = orderedCount S 2 (B (orderedCount S 1 v)) :=
  DFunLike.congr_fun (datedGap_block_zero_op S B) v

/-- The adjoint with vacuum in the spectator factor is the reversed compression. -/
theorem datedGap_block_zero_adjoint {H : Hilbert} (S : Sectors H) (B : Op H) (v : H.E) :
    (datedGapBlock S 0 B).adjoint v = orderedCount S 1 (B.adjoint (orderedCount S 2 v)) := by
  have hAdj := congrArg (fun M : Op H => M.adjoint) (datedGap_block_zero_op S B)
  rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp, orderedCount_adjoint,
    orderedCount_adjoint] at hAdj
  exact DFunLike.congr_fun hAdj v

end QG.Scalar.Scattering
