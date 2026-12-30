import QG.Scalar.Scattering.LateTime.Waves.LateSplitArm
import QG.Scalar.Scattering.LateTime.Waves.LateManyPolynomial

/-! It suffices to propagate split coefficients through the single
shift and the count compression on an arbitrarily small fixed gate. -/

noncomputable section
open Filter Set
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel Boson Canonical RadialRegistration

variable {c : Constants} {x : Realized c} {S : Sectors x.H} {p : Packets x}
    {f : Factors x} {w : Field x} {z : Residues p f w} {M : Ends z}
    {A : CollisionData} {R : RadialProduct.Data p A f} {T : Op x.H} {n d : ℕ}

theorem LatePacketFlight.arm (h : LatePacketFlight M R S n (8*d))
    (hm : OrderedColumns S T M) (hF : x.F = S.fock c.hbar) (hn : 2 ≤ n)
    (hp : LowerClockPrescription R.low) (core : FullCollisionCoreBounds p A)
    (g : GeneratorLaw p A true) (hgain : LowerGainOrdinaryRows p A)
    (hprice : LateOrdinaryRows p A)
    (hshift : ∀ r, LateManyAction x r (r+1)
      (hardShiftGatedSkew R.low.shifts.small.1 hp.half))
    (hins : ∀ r, ∀ᶠ b in 𝓝[>] (0 : ℝ), ∀ G : LowerClockGatedOperator p A R.ϑ R.bands b,
      LateManyAction x r r (lateCompression G r)) :
    LateArmControl M n d true := by
  obtain ⟨N,hpacket⟩ := h.polynomial hm hF hp core g hgain hprice
  let k := 8*d
  let L := N+2*k+k*(k+2)
  obtain ⟨e,he,hG⟩ := exists_lowerClockGatedOperator p A R.ϑ R.bands
    core.ratio_eq core.mark_radius hp.rows
  obtain ⟨b,hb,hact⟩ := ((eventually_mem_set.mpr (Ioc_mem_nhdsGT he)).and
    ((eventually_all_finset (Finset.range (L+1))).mpr fun r _ => hins r)).exists
  obtain ⟨G⟩ := hG b hb
  exact (hpacket hb.1 G).arm hF hn (late_many_polynomial hp G N k (fun r _ => hshift r)
    (fun r hr => hact r (Finset.mem_range.mpr (Nat.lt_succ_of_le hr)) G))

end QG.Scalar.Scattering
