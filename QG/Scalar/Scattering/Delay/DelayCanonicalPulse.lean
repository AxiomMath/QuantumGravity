import QG.Scalar.Scattering.Delay.DelayMeshFlow
import QG.Scalar.Scattering.Delay.DelayPhysicalPulseEnds

/-! The abstract canonical pulse is furnished by the two exact closed
physical piece flows. -/

noncomputable section

open Filter NormedSpace ContinuousLinearMap
open scoped Topology InnerProductSpace

namespace QG.Scalar.Scattering

open ScalarModel Canonical.RadialDelay Canonical.RadialGroup Canonical.LogMass

variable {c : Constants} {x : Realized c} {M : UpperMesh}

open private Piece P circleMeshPiece correction correction_support correction_summable from QG.Scalar.Scattering.Delay.DelayMeshUnitary
open private delayCircleGenerator_support from QG.Scalar.Scattering.Delay.DelayCirclePiece
open private delaySupported_product delayPulsePiece delayPulsePiece_unitary delayPulsePiece_support
  from QG.Scalar.Scattering.Delay.DelayPulseAssembly
open private meshProjection meshProjection_hasSum from QG.Scalar.Scattering.Delay.DelayMeshFlowGraph
open private meshExpPiece meshExpPiece_unitary meshExpPiece_support from QG.Scalar.Scattering.Delay.DelayMeshFlowRun
open private delayPna_low_count activeMeshGenerator activeMeshGenerator_skew
  activeMeshGenerator_support from QG.Scalar.Scattering.Delay.DelayPhysicalPulse

private def shiftPiece (i : Piece) : Piece := (2 + i.1, i.2)

private theorem shiftPiece_injective : Function.Injective shiftPiece := by
  rintro ⟨n,a⟩ ⟨m,b⟩ h
  simp only [shiftPiece, Prod.mk.injEq, Nat.add_left_cancel_iff] at h
  exact Prod.ext h.1 h.2

private theorem not_mem_range_shiftPiece (i : Piece) (hi : i ∉ Set.range shiftPiece) : i.1 < 2 := by
  rcases i with ⟨n,a⟩
  by_contra! hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  exact hi ⟨(k,a), rfl⟩

private theorem delayMeshFlow_entries (d : Design c M) (X : Piece → Op x.H)
    (hX : ∀ i, X i ∈ skewAdjoint (Op x.H))
    (hP : ∀ i, P d i * X i = X i ∧ X i * P d i = X i)
    (law : ℕ → ℤ → x.H.E → x.H.E → ℂ → Prop)
    (hentry : ∀ k a u v, law k a u v ⟪v, X (2+k,a) u⟫_ℂ) :
    (delayMeshFlow d X hX hP).entries (Canonical.RadialPulse.pieces law) := by
  intro _ _ u v y _ _ _ _ hy
  obtain ⟨hys, hyi⟩ := (delayMeshRun_hasDerivAt_iff d X hX hP u y).mp hy
  have hs : HasSum (fun i => P d i y) y := by
    have h := (meshProjection_hasSum d y).1
    change HasSum (fun i => P d i y) (meshProjection d y) at h
    rwa [hys] at h
  have hh : HasSum (fun i => ⟪v, X i u⟫_ℂ) ⟪v,y⟫_ℂ :=
    (innerSL ℂ v).hasSum (hs.congr_fun fun i => (hyi i).symm)
  refine ⟨fun i => ⟪v, X (shiftPiece i) u⟫_ℂ, fun k a => hentry k a u v, ?_⟩
  exact (shiftPiece_injective.hasSum_iff (fun i hi => by
    have h0 : P (x := x) d i = 0 := delayPna_low_count d i.1 i.2 (not_mem_range_shiftPiece i hi)
    rw [← DFunLike.congr_fun (hP i).2 u, mul_apply_eq_comp, h0, zero_apply, map_zero, inner_zero_right])).mpr hh

private def circleMeshGenerator (p : Packets x) (A : CollisionData) (d : Design c M)
    (ϑ : Cutoff) (i : Piece) : Op x.H := delayCircleGenerator p A d ϑ i.1 i.2

private theorem circleMeshGenerator_skew (p : Packets x) (A : CollisionData) (d : Design c M)
    (ϑ : Cutoff) (i : Piece) : circleMeshGenerator p A d ϑ i ∈ skewAdjoint (Op x.H) :=
  delayCircleGenerator_skew p A d ϑ i.1 i.2

private theorem circleMeshGenerator_support (p : Packets x) (A : CollisionData) (d : Design c M)
    (ϑ : Cutoff) (i : Piece) : P d i * circleMeshGenerator p A d ϑ i = circleMeshGenerator p A d ϑ i ∧
      circleMeshGenerator p A d ϑ i * P d i = circleMeshGenerator p A d ϑ i :=
  delayCircleGenerator_support p A d ϑ i.1 i.2

/-- The exact canonical active and circle flows with their shared
realized total log-mass carrier. -/
def delayCanonicalPulse (p : Packets x) (A : CollisionData) (d : Design c M) (ϑ : Cutoff) :
    Canonical.RadialPulse.Pulse A p ϑ d where
  total := delayPieceCarrier x d ϑ
  first := delayMeshFlow d (activeMeshGenerator p A d ϑ) (activeMeshGenerator_skew p A d ϑ)
    (activeMeshGenerator_support p A d ϑ)
  second := delayMeshFlow d (circleMeshGenerator p A d ϑ) (circleMeshGenerator_skew p A d ϑ)
    (circleMeshGenerator_support p A d ϑ)
  activeStar := delayMeshFlow_entries d (activeMeshGenerator p A d ϑ)
    (activeMeshGenerator_skew p A d ϑ) (activeMeshGenerator_support p A d ϑ) _
    (fun k a u v => by
      have hk : 2 ≤ 2 + k := Nat.le_add_right 2 k
      simpa only [activeMeshGenerator, Prod.fst, Prod.snd, hk, ite_true, Nat.add_sub_cancel_left]
        using delayStarGenerator_entry p A d ϑ k a u v)
  delayed := delayMeshFlow_entries d (circleMeshGenerator p A d ϑ)
    (circleMeshGenerator_skew p A d ϑ) (circleMeshGenerator_support p A d ϑ) _
    (fun k a u v => delayCircleGenerator_entry p A d ϑ k a u v)

private theorem delayMeshProduct_apply (d : Design c M) (U V : Piece → Op x.H)
    (hU : ∀ i, U i ∈ unitary (Op x.H)) (hV : ∀ i, V i ∈ unitary (Op x.H))
    (hP : ∀ i, P d i * U i = U i * P d i ∧ (1 - P d i) * U i = 1 - P d i)
    (hQ : ∀ i, P d i * V i = V i * P d i ∧ (1 - P d i) * V i = 1 - P d i) (v : x.H.E) :
    delayMeshIsometry d (fun i => U i * V i) (fun i => (unitary (Op x.H)).mul_mem (hU i) (hV i))
      (fun i => delaySupported_product _ _ _ (hP i) (hQ i)) v =
        delayMeshIsometry d U hU hP (delayMeshIsometry d V hV hQ v) := by
  let w := delayMeshIsometry d V hV hQ v
  let UV := fun i => U i * V i
  have hU' (i : Piece) (z : x.H.E) : correction U i (P d i z) = correction U i z :=
    DFunLike.congr_fun (correction_support d U hP i).2 z
  have hV' (i : Piece) (z : x.H.E) : correction V i (P d i z) = correction V i z :=
    DFunLike.congr_fun (correction_support d V hQ i).2 z
  have hUV' (i : Piece) (z : x.H.E) : correction UV i (P d i z) = correction UV i z :=
    DFunLike.congr_fun (correction_support d UV (fun j => delaySupported_product _ _ _ (hP j) (hQ j)) i).2 z
  have h (i : Piece) : correction UV i v = correction V i v + correction U i w := by
    rw [← hUV', ← hV', ← hU', delayMeshIsometry_piece]
    change U i (V i (P d i v)) - P d i v =
      (V i (P d i v) - P d i v) + (U i (V i (P d i v)) - V i (P d i v))
    abel
  change v + ∑' i, correction UV i v = w + ∑' i, correction U i w
  rw [tsum_congr h, (correction_summable d V hV hQ v).tsum_add (correction_summable d U hU hP w), ← add_assoc]
  rfl

theorem delayCanonicalPulse_apply (p : Packets x) (A : CollisionData) (d : Design c M) (ϑ : Cutoff) :
    (delayCanonicalPulse p A d ϑ).apply = delayPhysicalPulse p A d ϑ := by
  ext v
  symm
  let X := activeMeshGenerator p A d ϑ
  let U := circleMeshPiece p A d ϑ (-1)
  let V := meshExpPiece X 1
  have h := delayMeshProduct_apply d U V
    (fun i => delayCircleEvolution_unitary p A d ϑ i.1 i.2 (-1))
    (meshExpPiece_unitary _ (activeMeshGenerator_skew p A d ϑ) 1)
    (fun i => delayCircleEvolution_piece p A d ϑ i.1 i.2 (-1))
    (meshExpPiece_support d _ (activeMeshGenerator_support p A d ϑ) 1) v
  change v + ∑' i, correction (fun j => U j * V j) i v = (delayCanonicalPulse p A d ϑ).apply v at h
  have he : (fun i => U i * V i) = delayPulsePiece p A d ϑ X false := by
    funext i
    simp [U, V, delayPulsePiece, meshExpPiece]
  rw [he] at h
  exact h

theorem delayCanonicalPulse_trivialEnds (p : Packets x) (A : CollisionData) (d : Design c M) (ϑ : Cutoff) :
    trivialEnds x (delayCanonicalPulse p A d ϑ).apply := by
  rw [delayCanonicalPulse_apply]
  exact delayPhysicalPulse_trivialEnds p A d ϑ

end QG.Scalar.Scattering
