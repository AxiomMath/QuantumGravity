import QG.Scalar.Scattering.Delay.FieldDelayStar
import QG.Scalar.Scattering.UpperClock.Operators.FieldOperatorLimits
import QG.Scalar.Scattering.Delay.DelayCanonicalPulse

/-! Uniform finite-piece approximation on each phase family of the delay mesh. -/

noncomputable section
open Filter MeasureTheory Set ContinuousLinearMap NormedSpace
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel Recognition Canonical RadialDelay LogMass

open private Piece P correction correction_support from QG.Scalar.Scattering.Delay.DelayMeshUnitary
open private meshProjection meshProjection_hasSum meshProjection_piece
  from QG.Scalar.Scattering.Delay.DelayMeshFlowGraph
open private meshExpPiece meshExpPiece_unitary meshExpPiece_support
  from QG.Scalar.Scattering.Delay.DelayMeshFlowRun
open private activeMeshGenerator activeMeshGenerator_skew activeMeshGenerator_support from QG.Scalar.Scattering.Delay.DelayPhysicalPulse
open private circleEndGenerator circleEndPiece circleEndPiece_unitary circleEndPiece_support
  from QG.Scalar.Scattering.Delay.DelayCircleMeshLimit
open private delayPna_low_count from QG.Scalar.Scattering.Delay.DelayPhysicalPulse
open private delaySinglePieceSet from QG.Scalar.Scattering.Delay.DelayPieceProjection
open private fieldEnergy_family_norm_le from QG.Scalar.Scattering.LowerClock.FieldFamilyCut

variable {c : Constants} {x : Realized c} {M : UpperMesh}
set_option autoImplicit false
set_option maxHeartbeats 850000

private theorem delayPiece_fieldPhase (d : Design c M) (i : Piece) {k : ℕ}
    (e : FieldEnergy c k) (v : x.H.E) (t : ℝ) :
    P d i (e.family x v t) = e.family x (P d i v) t := by
  apply wave_extensionality x.F
  intro m
  by_cases hm : m = k
  · subst m
    filter_upwards [delayPna_wave x d i.1 i.2 (e.family x v t) k,
      delayPna_wave x d i.1 i.2 v k, (fieldSectorPhase_wave x e.measurable e.symm t v).1,
      (fieldSectorPhase_wave x e.measurable e.symm t (P d i v)).1] with q h₁ h₂ h₃ h₄
    change x.F.wave k (e.family x v t) q = _ at h₃
    change x.F.wave k (e.family x (P d i v) t) q = _ at h₄
    rw [h₁, h₄, h₂]
    by_cases hq : q ∈ delaySinglePieceSet c d i.1 i.2 k
    · rw [indicator_of_mem hq, indicator_of_mem hq, h₃]
    · rw [indicator_of_notMem hq, indicator_of_notMem hq, smul_zero]
  · filter_upwards [delayPna_wave x d i.1 i.2 (e.family x v t) m,
      e.other x v t hm, e.other x (P d i v) t hm] with q h₁ hz h₂
    rw [h₁, h₂]
    by_cases hq : q ∈ delaySinglePieceSet c d i.1 i.2 m
    · rw [indicator_of_mem hq]
      exact hz
    · rw [indicator_of_notMem hq, Pi.zero_apply]

private theorem fieldDelayMeshIsometry (d : Design c M) (U : Piece → Op x.H)
    (hU : ∀ i, U i ∈ unitary (Op x.H))
    (hP : ∀ i, P d i * U i = U i * P d i ∧ (1 - P d i) * U i = 1 - P d i)
    (out : Bool) (hA : ∀ i, FieldAction out (fieldFamilies x) (fieldFamilies x) (U i)) :
    FieldAction out (fieldFamilies x) (fieldFamilies x)
      (delayMeshIsometry d U hU hP).toContinuousLinearMap := by
  classical
  apply FieldAction.families
  intro k e v
  let W := delayMeshIsometry d U hU hP
  let R := W.toContinuousLinearMap - 1
  let C := correction U
  let w := meshProjection d v
  let F (t : ℝ) := fieldSectorPhase x e.measurable t
  have hc (i : Piece) (u : x.H.E) : C i (P d i u) = C i u :=
    DFunLike.congr_fun (correction_support d U hP i).2 u
  have hR (u : x.H.E) : R u = ∑' i, C i u := by
    change (u + ∑' i, C i u) - u = _
    abel
  have hproj (t : ℝ) : R (F t v) = R (F t w) := by
    rw [hR, hR]
    refine tsum_congr fun i => ?_
    rw [← hc i (F t v), ← hc i (F t w)]
    change C i (P d i (e.family x v t)) = C i (P d i (e.family x w t))
    rw [delayPiece_fieldPhase, delayPiece_fieldPhase, meshProjection_piece]
  have hsingle (i : Piece) (t : ℝ) : R (F t (P d i v)) = C i (F t v) := by
    rw [hR, tsum_eq_single i]
    · change C i (e.family x (P d i v) t) = _
      rw [← delayPiece_fieldPhase, hc]
      rfl
    · intro j hj
      rw [← hc j]
      change C j (P d j (e.family x (P d i v) t)) = _
      rw [delayPiece_fieldPhase, delayPna_disjoint x d hj]
      change C j (F t 0) = _
      rw [map_zero, map_zero]
  apply fieldClose_approx
  intro ε hε
  have hs : HasSum (fun i => P d i v) w := (meshProjection_hasSum d v).1
  obtain ⟨s, hs⟩ := ((Metric.tendsto_nhds.mp hs) (ε / 2) (half_pos hε)).exists
  rw [dist_comm, dist_eq_norm] at hs
  let A : Op x.H := 1 + ∑ i ∈ s, C i
  have hA' : FieldAction out (fieldFamilies x) (fieldFamilies x) A :=
    (FieldAction.one out _).add (FieldAction.sum s C fun i _ => (hA i).sub (FieldAction.one out _))
  refine ⟨fun t => A (e.family x v t), hA' _ (e.mem x v), .of_forall fun t => ?_⟩
  let a := ∑ i ∈ s, P d i v
  have he : W (F t v) - A (F t v) = R (F t (w - a)) := by
    have hfinite : R (F t a) = ∑ i ∈ s, C i (F t v) := by
      simp only [a, map_sum, hsingle]
    rw [map_sub, map_sub, hfinite, ← hproj]
    simp only [A, add_apply, sum_apply, one_apply_eq_self, R, sub_apply,
      LinearIsometry.coe_toContinuousLinearMap]
    abel
  change ‖W (F t v) - A (F t v)‖ ≤ ε
  rw [he]
  calc
    ‖R (F t (w-a))‖ ≤ ‖W (F t (w-a))‖ + ‖F t (w-a)‖ := norm_sub_le _ _
    _ = 2 * ‖F t (w-a)‖ := by rw [W.norm_map, two_mul]
    _ ≤ 2 * ‖w-a‖ := mul_le_mul_of_nonneg_left (fieldEnergy_family_norm_le x e (w-a) t) (by norm_num)
    _ ≤ ε := by linarith [show ‖w-a‖ < ε/2 from hs]

private theorem fieldDelayMeshRun (d : Design c M) (X : Piece → Op x.H)
    (hX : ∀ i, X i ∈ skewAdjoint (Op x.H))
    (hP : ∀ i, P d i * X i = X i ∧ X i * P d i = X i)
    (s : ℝ) (out : Bool) (hA : ∀ i, FieldAction out (fieldFamilies x) (fieldFamilies x) (X i)) :
    FieldAction out (fieldFamilies x) (fieldFamilies x) (unitaryOp (delayMeshRun d X hX hP s)) := by
  refine fieldDelayMeshIsometry d (meshExpPiece X s) (meshExpPiece_unitary X hX s)
    (meshExpPiece_support d X hP s) out fun i => ?_
  unfold meshExpPiece
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ), RCLike.ofReal_eq_complex_ofReal]
  exact fieldFamilies_exp ((hA i).smul _)

private theorem fieldDelayActiveMeshGenerator (p : Packets x) (A : CollisionData)
    (d : Design c M) (ϑ : Cutoff) (out : Bool) (i : Piece) :
    FieldAction out (fieldFamilies x) (fieldFamilies x) (activeMeshGenerator p A d ϑ i) := by
  unfold activeMeshGenerator
  split
  · exact fieldDelayStar p A d ϑ _ _ out
  · simpa only [sub_self] using (FieldAction.one out (fieldFamilies x)).sub (FieldAction.one out _)

/-- The installed active-star mesh flow preserves the field families at every signed parameter. -/
theorem fieldDelayActiveMesh (p : Packets x) (A : CollisionData) (d : Design c M)
    (ϑ : Cutoff) (s : ℝ) (out : Bool) :
    FieldAction out (fieldFamilies x) (fieldFamilies x)
      (unitaryOp ((delayCanonicalPulse p A d ϑ).first.run s)) :=
  fieldDelayMeshRun d _ (activeMeshGenerator_skew p A d ϑ)
    (activeMeshGenerator_support p A d ϑ) s out (fieldDelayActiveMeshGenerator p A d ϑ out)

/-- Both signs of the half-quartic comparison mesh preserve the field families. -/
theorem fieldDelayCircleEndMesh (p : Packets x) (A : CollisionData) (d : Design c M)
    (ϑ : Cutoff) (sign : Bool) (s : ℝ) (out : Bool) :
    FieldAction out (fieldFamilies x) (fieldFamilies x) (unitaryOp (delayCircleEndMesh p A d sign s)) := by
  refine fieldDelayMeshIsometry d (circleEndPiece p A d sign s) (circleEndPiece_unitary p A d sign s)
    (circleEndPiece_support p A d sign s) out fun i => ?_
  unfold circleEndPiece
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ), RCLike.ofReal_eq_complex_ofReal]
  apply fieldFamilies_exp
  apply FieldAction.smul
  unfold circleEndGenerator
  apply FieldAction.smul
  rcases i with ⟨n, a⟩
  by_cases hn : 2 ≤ n
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    exact fieldDelayQuartic p A d ϑ k a out
  · have h := delayPna_low_count (x := x) d n a (lt_of_not_ge hn)
    simpa only [P, Prod.fst, Prod.snd, h, zero_mul, sub_self] using
      (FieldAction.one out (fieldFamilies x)).sub (FieldAction.one out _)

end QG.Scalar.Scattering
