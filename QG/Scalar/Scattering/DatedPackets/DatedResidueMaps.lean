import QG.Scalar.Scattering.DatedPackets.DatedResidueSlot
import QG.Scalar.Scattering.DatedPackets.DatedPacketTensor
import QG.Scalar.Scattering.DatedPackets.DatedPacketPartition

/-! The residue and its correction in every external slot. A selected slot
costs two powers on the whole ordered sector, even for correlated labels. -/

noncomputable section

open Filter MeasureTheory Set Finset
open scoped InnerProductSpace Topology

namespace QG.Scalar.Scattering
open ScalarModel Boson Canonical

variable {c : Constants} {x : Realized c} {p : Packets x} {f : Factors x}
    {w : Field x} {z : Residues p f w} {S : Sectors x.H} {T : Op x.H} {M : Ends z}
    {n : ℕ} {j : Fin n → MarkKind}
variable {L r : ℝ}

/-- The empty choice applies just the forward residue in every slot.
On the low ball the sum over all choices is the identity. -/
structure DatedResidueMaps (z : Residues p f w) (j : Fin n → MarkKind) (L r : ℝ) where
  piece : ∀ J : Finset (Fin n), DatedPacketMap c
    (fun i => if i ∈ J then datedResidueError z L (j i) else z.z (j i))
    (2^n * r^(2*J.card))
  support : ∀ J u, Ordered (cartesian c u) →
    (∀ᵐ q ∂volume, cartesian c u q ≠ 0 → ∀ i, ‖q i‖ ≤ 1/L) →
      ∀ᵐ q ∂volume, cartesian c ((piece J).act u) q ≠ 0 → ∀ i, ‖q i‖ ≤ 1/L
  partition : ∀ u, Ordered (cartesian c u) →
    (∀ᵐ q ∂volume, cartesian c u q ≠ 0 → ∀ i, ‖q i‖ ≤ 1/L) →
      cartesian c u =ᵐ[volume] ∑ J, cartesian c ((piece J).act u)

/-- This presents the same empty piece for exact inverse cancellation. -/
def DatedResidueMaps.forward (P : DatedResidueMaps z j L r) :
    DatedPacketMap c (fun i => z.z (j i)) (2^n) where
  act := (P.piece ∅).act
  ordered := (P.piece ∅).ordered
  bound u hu := by simpa using (P.piece ∅).bound u hu
  linear := (P.piece ∅).linear
  product g hg := by simpa using (P.piece ∅).product g hg

theorem datedResidue_maps (z : Residues p f w) (j : Fin n → MarkKind) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, Nonempty (DatedResidueMaps z j L (L ^ (-1+ε))) := by
  filter_upwards [datedResidue_slot z (mul_pos (show (0 : ℝ) < 2 by norm_num) hε),
    eventually_gt_atTop (0 : ℝ)] with L h hL
  let r := L ^ (-1+ε)
  let s (i : Fin n) := z.z (j i)
  let t (i : Fin n) := datedResidueError z L (j i)
  have hr : L ^ (-2+2*ε) = r^2 := by
    unfold r
    rw [← Real.rpow_mul_natCast hL.le]
    congr 1
    push_cast
    ring
  let B (J : Finset (Fin n)) (i : Fin n) := 2 * (if i ∈ J then r^2 else 1)
  have hB (J : Finset (Fin n)) (i : Fin n) : 0 ≤ B J i := by
    unfold B
    split <;> positivity
  have hprod (J : Finset (Fin n)) : (∏ i, B J i) = 2^n * r^(2*J.card) := by
    unfold B
    rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, pow_mul]
    simp
  have hp (J : Finset (Fin n)) :
      Nonempty (DatedPacketMap c (fun i => if i ∈ J then t i else s i) (2^n * r^(2*J.card))) := by
    rw [← hprod]
    refine datedPacket_tensor p _ _ (hB J) ?_ ?_
    · intro i g hg
      split
      · exact ((h (j i)).1 g hg).2
      · exact ((h (j i)).1 g hg).1
    · intro i
      unfold B
      by_cases hi : i ∈ J
      · rw [ite_eq_left hi, ite_eq_left hi]
        obtain ⟨U,hU,hg⟩ := (h (j i)).2.2.2
        rw [hr] at hU
        exact ⟨U,hU.trans (by nlinarith [sq_nonneg r]),hg⟩
      · rw [ite_eq_right hi, ite_eq_right hi,mul_one]
        exact (h (j i)).2.2.1
  let A := fun J => Classical.choice (hp J)
  refine ⟨A,?_,?_⟩
  · intro J u hu hs
    apply (A J).support _ hu hs
    intro i g hg hb
    split
    · exact ((h (j i)).2.1 g hg hb).2.1
    · exact ((h (j i)).2.1 g hg hb).1
  · intro u hu hs
    refine (datedPacket_partition (s := s) (t := t) A
      (fun i g hg hb => ((h (j i)).2.1 g hg hb).2.2) hu hs).trans ?_
    apply EventuallyEq.of_eq
    funext q a
    simp only [cartesian, Finset.sum_apply, Finset.sum_div]

end QG.Scalar.Scattering
