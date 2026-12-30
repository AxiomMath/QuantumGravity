import QG.Scalar.Scattering.Trees.Expansion.DatedCubicLayer
import QG.Scalar.Scattering.DatedPackets.DatedRestoreSlot

/-! On restoring any one slot, the degree-zero and degree-one
coefficients still read an ordered label on the original annulus. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace QG.Scalar.Scattering
open ScalarModel Boson Fields Canonical

variable {c : Constants} {x : Realized c} {p : Packets x} {f : Factors x}
    {w : Field x} {z : Residues p f w} {S : Sectors x.H} {T : Op x.H}
    {n k : ℕ} {j : Fin n → MarkKind} {Γ : Fin 2 → Spectrum x.H} {L r : ℝ}

variable {white : WhiteBasis} {a R σ : ℝ}

namespace DatedFlightColumns

theorem restored_end (C : ∀ i : Fin n → MarkKind, DatedFlightColumns z S T i)
    (hx : x.θ.boundary = (lateShear c).boundary S white) (ha : Assigned x f)
    (hvac : z.vacuum = fun j g => x.J (cutMark (lateShear c) S white j g))
    (P : DatedResidueFamily z n (a*R)⁻¹ σ) (i : EndKind n) (t : ℝ)
    (ha' : 0 < a) (tensor : Bool) {u : Sector n} (hu : Ordered (cartesian c u))
    (hb : DatedBand r R (cartesian c u))
    (ht : ∀ q s, u q s ≠ 0 → ∀ i, if tensor then s i ≠ sc else s i = sc) :
    let U := bareCoefficient C Γ P i t (rescalePacket a u)
    let X := cubicEnd C Γ P i t (rescalePacket a u)
    ∃ (I : Finset (Finset (Fin n))) (v : Finset (Fin n) → Sector n),
      (∀ J, Ordered (cartesian c (v J)) ∧ DatedBand r R (cartesian c (v J)) ∧
        (∀ q s, v J q s ≠ 0 → ∀ i, if tensor then s i ≠ sc else s i = sc)) ∧
      (∀ k ≤ 1, X k = U k) ∧
      (∀ k ≤ 1, U (k+2) = X (k+2) +
        ∑ J ∈ I, bareCoefficient C Γ P i t (rescalePacket a (v J)) k) := by
  cases i with
  | none =>
    intro U X
    exact ⟨∅,fun _ => u,fun _ => ⟨hu,hb,ht⟩,fun _ _ => rfl,
      fun _ _ => by rw [Finset.sum_empty,add_zero]; rfl⟩
  | some i =>
    intro U X
    choose v hv hband hs he using
      fun J => (P i).restore hx ha hvac J ha' tensor hu hb ht
    refine ⟨Finset.univ.filter (fun J => J.card = 1),v,fun J => ⟨hv J,hband J,hs J⟩,?_,?_⟩
    · intro k hk
      exact (C i).cubic_low Γ (P i) t _ hk
    · intro k hk
      exact (C i).coefficient_residue Γ (P i) t (ordered_rescale c _ ha' u hu)
        (fun J => rescalePacket a (v J)) (fun J => ordered_rescale c _ ha' _ (hv J)) he hk

end DatedFlightColumns

end QG.Scalar.Scattering
