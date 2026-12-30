import QG.Scalar.Scattering.Collision.Angular.FullMixedCrossing
import QG.Scalar.Scattering.Collision.Generators.FullSignedComparison
import QG.Scalar.Scattering.AnnularFrames.CellAnnularSpectral
import QG.Scalar.Scattering.UpperClock.Operators.UpperCellCompression

/-! The exact full generator column on the physical mixed band. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Scattering

open ScalarModel Recognition Canonical.CellFrame

open private append_empty from QG.Scalar.Scattering.Clustering.NoSpectators
open private mixedPairProjection_spectator from QG.Scalar.Scattering.Collision.Angular.MixedPairProjection
open private energy_number_commute from QG.Scalar.Scattering.UpperClock.Operators.UpperCellCompression

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData}

private theorem mixedPairProjection_charge_apply {S : Set Four} (hS : MeasurableSet S)
    (u : x.H.E) :
    mixedPairProjection x (x.F.charge.P S u) = x.F.charge.P S (mixedPairProjection x u) := by
  classical
  apply wave_extensionality x.F
  intro n
  filter_upwards [mixedPairProjection_wave x n (x.F.charge.P S u),
    x.F.particles S hS n (mixedPairProjection x u), mixedPairProjection_wave x n u,
    x.F.particles S hS n u] with k h₁ h₂ h₃ h₄
  funext i
  by_cases hi : mixedPairOccupation i
  · rw [h₁ i, ite_eq_left hi, h₄, h₂]
    split <;> simp [h₃ i, hi]
  · rw [h₁ i, ite_eq_right hi, h₂]
    split <;> simp [h₃ i, hi]

private theorem numberTwo_mixedPairProjection (w : x.H.E) :
    x.F.number.P {(2 : ℝ)} (mixedPairProjection x w) = mixedPairProjection x w := by
  classical
  apply wave_extensionality x.F
  intro n
  filter_upwards [x.F.count {(2 : ℝ)} (measurableSet_singleton _) n (mixedPairProjection x w),
    mixedPairProjection_wave x n w] with k hq hm
  by_cases hn : n = 2
  · subst n
    simpa only [mem_singleton_iff, Nat.cast_ofNat, ite_true] using hq
  · have hn' : (n : ℝ) ∉ ({2} : Set ℝ) := by
      intro h
      have he : (n : ℝ) = ((2 : ℕ) : ℝ) := h
      exact hn (by exact_mod_cast he)
    rw [hq, ite_eq_right hn']
    funext i
    simp [hm i, mixedPairOccupation, hn]

private theorem numberTwo_count (w : x.H.E) :
    finiteCount x 2 (x.F.number.P {(2 : ℝ)} w) := by
  classical
  apply (finiteCount_iff 2 _).mpr
  intro n hn
  have hn' : (n : ℝ) ∉ ({2} : Set ℝ) := by
    intro h
    have he : (n : ℝ) = ((2 : ℕ) : ℝ) := h
    exact (ne_of_gt hn) (by exact_mod_cast he)
  change ∀ᵐ k ∂volume, x.F.wave n (x.F.number.P {(2 : ℝ)} w) k = (0 : Spins n → ℂ)
  simpa only [ite_eq_right hn'] using x.F.count {(2 : ℝ)} (measurableSet_singleton _) n w

private theorem liftElement_two_core (p : Packets x) (M : BlockLaw) (u w : x.H.E) :
    liftElement p M 2 u w = lifted p M 2 2 0 u w := by
  unfold liftElement
  rw [Finset.sum_eq_single_of_mem 2 (by decide)]
  · rw [Finset.sum_eq_single_of_mem 2 (by decide)]
    · rw [Finset.sum_eq_single_of_mem 0 (by decide)]
      intro n _ hn
      have h : ¬ 2 ≤ 2 - n := by omega
      simp [lifted, h]
    · intro b hb hne
      have hb₂ : b < 2 := by have := Finset.mem_range.mp hb; omega
      exact Finset.sum_eq_zero fun n _ => by
        have h : ¬ 2 ≤ b - n := by omega
        simp [lifted, h]
  · intro a ha hne
    have ha₂ : a < 2 := by have := Finset.mem_range.mp ha; omega
    exact Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun n _ => by
      have h : ¬ 2 ≤ a - n := by omega
      simp [lifted, h]

private theorem adjustedPair_mixed_test (p : Packets x) (A : CollisionData)
    {u w : x.H.E} (hu : mixedPairProjection x u = u) :
    lifted p (adjustedPairAndMarksBlock A c) 2 2 0 u w =
      lifted p (adjustedPairAndMarksBlock A c) 2 2 0 u (mixedPairProjection x w) := by
  classical
  have hBlock : adjustedPairAndMarksBlock A c 2 2 = pairKernel A c true := by
    simp [adjustedPairAndMarksBlock, originalMarkBlock, addedMarkBlock]
  simp only [lifted, le_refl, and_self, ite_true, hBlock]
  congr 1
  have hμ := p.coarea 2 2 (by decide) (by decide)
  obtain ⟨hL, hR⟩ := ae_shell_projections hμ (local_marginals hμ)
  apply Finset.sum_congr rfl
  intro a _
  apply integral_congr_ae
  filter_upwards [mixedPairProjection_spectator x (r := 2) u a,
    mixedPairProjection_spectator x (r := 2) w a] with k hleft hright
  apply integral_congr_ae
  filter_upwards [hL.ae hleft, hR.ae hright] with z hp hq
  unfold contraction
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hpi := hp i
  have hqj := hq j
  simp only [append_empty, mixedPairOccupation_two, hu] at hpi hqj
  by_cases hi : mixedPair i
  · by_cases hj : mixedPair j
    · rw [hqj, ite_eq_left hj]
    · rw [pairKernel_mixed_to_unmixed A c true z.1 z.2 i j hi hj]
      simp only [mul_zero, zero_mul]
  · have hzero : spectator x u k a z.1 i = 0 := by simpa only [ite_eq_right hi] using hpi
    simp only [hzero, mul_zero]

private theorem fullCoreOperator_pair_mixed_test (h : FullCollisionCoreBounds p A)
    (u w wM : collisionCoreSubmodule x)
    (hu : mixedPairProjection x u = (u : x.H.E))
    (hu₂ : finiteCount x 2 u) (hw₂ : finiteCount x 2 w)
    (hwM : (wM : x.H.E) = mixedPairProjection x w)
    (hwM₂ : finiteCount x 2 wM) :
    ⟪(w : x.H.E), h.fullCoreOperator u⟫_ℂ = ⟪(wM : x.H.E), h.fullCoreOperator u⟫_ℂ := by
  rw [h.fullCoreOperator_pair_inner u w hu₂ hw₂, h.fullCoreOperator_pair_inner u wM hu₂ hwM₂]
  unfold FullCollisionCoreBounds.baseCoreOperator
  rw [collisionLiftCoreOperator_inner, collisionLiftCoreOperator_inner,
    collisionCoreElement_eq p _ _ _ hu₂ hw₂,
    collisionCoreElement_eq p _ _ _ hu₂ hwM₂,
    liftElement_two_core, liftElement_two_core, hwM]
  exact adjustedPair_mixed_test p A hu

/-- On the actual projected mixed band, the bounded diagonal and crossing
are the full generator column. Its crossing has no two-particle part. -/
theorem FullCollisionCoreBounds.mixedBandCrossing_graph
    (h : FullCollisionCoreBounds p A) {D : ℝ} {u : x.H.E} (hu : fullMixedBandProjection x D u = u) :
    let B := h.mixedBandDiagonal D
    let V := h.mixedBandCrossing D
    Graph h.fullSignedRealization.K.operator u (B u + V u) ∧
    x.F.number.P {(2 : ℝ)} (V u) = 0 ∧
    finiteCount x 2 (B u) ∧ boundedEnergy x D (V u) ∧
    ∀ m : ℝ, massCut x m u = u →
      massCut x m (B u) = B u ∧ massCut x m (V u) = V u := by
  let P := fullMixedBandProjection x D
  let M := mixedPairProjection x
  let Q := x.F.number.P {(2 : ℝ)}
  let B := h.mixedBandDiagonal D
  let V := h.mixedBandCrossing D
  have huE : boundedEnergy x D u := hu ▸ fullMixedBandProjection_energy x D u
  have hu₂ : finiteCount x 2 u := hu ▸ fullMixedBandProjection_count x D u
  have huM : M u = u := hu ▸ fullMixedBandProjection_mixed x D u
  let uC : collisionCoreSubmodule x := ⟨u, 2, D, huE, hu₂⟩
  let y := h.fullCoreOperator uC
  have hyGraph : Graph h.fullSignedRealization.K.operator u y := by
    change Graph h.fullSignedSpectrum.operator (uC : x.H.E) (h.fullCoreOperator uC)
    rw [h.fullSignedSpectrum_operator]
    exact graphMem.mpr (LinearPMap.le_graph_of_le h.fullCoreOperator.le_closure
      (h.fullCoreOperator.mem_graph uC))
  have hyCharge (S : Set Four) (hS : MeasurableSet S) (hSu : x.F.charge.P S u = u) :
      x.F.charge.P S y = y := by
    have hG := generator_charge h.fullSignedRealization_generator hS hyGraph
    change Graph h.fullSignedRealization.K.operator (x.F.charge.P S u) (x.F.charge.P S y) at hG
    rw [hSu] at hG
    exact QG.Spectral.graphUnique hG hyGraph
  have hyE : boundedEnergy x D y := by
    change x.F.energy.P (Iic D) y = y
    rw [x.F.totalEnergy _ measurableSet_Iic]
    apply hyCharge _ (measurable_fst measurableSet_Iic)
    rw [← x.F.totalEnergy _ measurableSet_Iic]
    exact huE
  have hB : B u = P y := by
    have hInput : compressionInput x D 3 u = uC :=
      Subtype.ext (collisionCompressionCut_fixed huE (finiteCount_mono (by decide : 2 ≤ 3) hu₂))
    change P (h.fullBandCompression D 3 (P u)) = P y
    rw [hu, h.fullBandCompression_apply, hInput, ← mul_apply_eq_comp,
      fullMixedBandProjection_collisionCompressionCut x D (by decide : 2 ≤ 3)]
  have hBM : B u = M y := hB.trans (mixedPairProjection_energy x hyE)
  have hBase : h.baseOneStepLift.compression D 3 u = h.baseCoreOperator uC :=
    h.baseOneStepLift.compression_eq_core uC huE hu₂ (by decide : 2 + 1 ≤ 3)
  have hOrd : h.ordinaryBandOperator D u = h.ordinaryCoreOperator uC := by
    have hcut : energyCutCore D uC = uC := Subtype.ext ((energyCutCore_coe D uC).trans huE)
    change h.ordinaryBandOperator D uC = _
    rw [h.ordinaryBandOperator_core, hcut]
  have hV : V u = y - B u := by
    change (1 - P) ((h.baseOneStepLift.compression D 3 + h.ordinaryBandOperator D) (P u)) = _
    rw [hu, add_apply, hBase, hOrd, ← h.fullCoreOperator_eq_add, sub_apply, one_apply_eq_self, hB]
  have hBE : boundedEnergy x D (B u) := hB.symm ▸ fullMixedBandProjection_energy x D y
  have hVE : boundedEnergy x D (V u) := by
    change x.F.energy.P (Iic D) (V u) = V u
    rw [hV, map_sub]
    exact congrArg₂ (· - ·) hyE hBE
  have hQM (w : x.H.E) : M (Q w) = M w := by
    have hEq : Q * M = M := ContinuousLinearMap.ext numberTwo_mixedPairProjection
    have hAdj := congrArg star hEq
    rw [star_mul, (mixedPairProjection_selfAdjoint x).star_eq,
      (x.F.number.symm _ (measurableSet_singleton _)).star_eq] at hAdj
    exact DFunLike.congr_fun hAdj w
  have hwE : boundedEnergy x D (Q (V u)) := by
    change x.F.energy.P (Iic D) (Q (V u)) = _
    rw [← mul_apply_eq_comp, (energy_number_commute x measurableSet_Iic
      (measurableSet_singleton (2 : ℝ))).eq, mul_apply_eq_comp]
    exact congrArg Q hVE
  let w : collisionCoreSubmodule x := ⟨Q (V u), 2, D, hwE, numberTwo_count (V u)⟩
  let wM : collisionCoreSubmodule x :=
    ⟨M w, 2, D, mixedPairProjection_energy x hwE, mixedPairProjection_finiteCount (w : x.H.E)⟩
  have hMw : M (Q (V u)) = 0 := by
    rw [hQM, hV, hBM, map_sub, mixedPairProjection_idempotent, sub_self]
  have hwY : ⟪Q (V u), y⟫_ℂ = 0 := by
    change ⟪(w : x.H.E), h.fullCoreOperator uC⟫_ℂ = 0
    rw [fullCoreOperator_pair_mixed_test h uC w wM huM hu₂
      (numberTwo_count (V u)) rfl (mixedPairProjection_finiteCount (w : x.H.E))]
    change ⟪M (Q (V u)), y⟫_ℂ = 0
    rw [hMw, inner_zero_left]
  have hwB : ⟪Q (V u), B u⟫_ℂ = 0 := by
    rw [hBM, ← mixedPairProjection_inner, hMw, inner_zero_left]
  have hQV : Q (V u) = 0 := by
    apply (inner_self_eq_zero (𝕜 := ℂ)).mp
    calc
      ⟪Q (V u), Q (V u)⟫_ℂ = ⟪Q.adjoint (Q (V u)), V u⟫_ℂ :=
        (ContinuousLinearMap.adjoint_inner_left Q _ _).symm
      _ = ⟪Q (V u), V u⟫_ℂ := by
        rw [(x.F.number.symm _ (measurableSet_singleton (2 : ℝ))).adjoint_eq,
          ← mul_apply_eq_comp, ← x.F.number.inter _ _ (measurableSet_singleton _)
          (measurableSet_singleton _), inter_self]
      _ = ⟪Q (V u), y - B u⟫_ℂ := congrArg (fun v => ⟪Q (V u), v⟫_ℂ) hV
      _ = 0 := by rw [inner_sub_right, hwY, hwB, sub_zero]
  change Graph h.fullSignedRealization.K.operator u (B u + V u) ∧ Q (V u) = 0 ∧
    finiteCount x 2 (B u) ∧ boundedEnergy x D (V u) ∧
    ∀ m : ℝ, massCut x m u = u → massCut x m (B u) = B u ∧ massCut x m (V u) = V u
  refine ⟨?_, hQV, hB.symm ▸ fullMixedBandProjection_count x D y, hVE, ?_⟩
  · have hSum : B u + V u = y := by rw [hV]; abel
    rw [hSum]
    exact hyGraph
  · intro m hm
    have hS := AnnularFrame.massEvent_measurable (c := c) m
    have hyM : massCut x m y = y := hyCharge _ hS hm
    have hBm : massCut x m (B u) = B u := by
      rw [hBM]
      change x.F.charge.P (AnnularFrame.massEvent (c := c) m) (M y) = M y
      rw [← mixedPairProjection_charge_apply hS]
      exact congrArg M hyM
    refine ⟨hBm, ?_⟩
    rw [hV, map_sub, hyM, hBm]

end QG.Scalar.Scattering
