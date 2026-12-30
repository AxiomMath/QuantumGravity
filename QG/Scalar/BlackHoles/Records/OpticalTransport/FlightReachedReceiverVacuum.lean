import QG.Scalar.BlackHoles.Records.OpticalTransport.FlightReachedReceiverExpansion

/-! The native reached guide chart starts at the original fresh vacuum. -/

noncomputable section
open Set MeasureTheory
open scoped Classical InnerProductSpace

namespace QG.Scalar.Records

open ScalarModel ScalarModel.Null ScalarModel.BH ScalarModel.BH.Driven ScalarModel.RecordTape Witness Recognition
open QG.Canonical.BH.Driven QG.Canonical.RelayBank QG.Canonical.OldExchange

variable {c : Constants} {x : Realized c} {F : Barrier} {d : Mesh} {R : ℝ}
variable {s₀ : ℕ} {t : Schedule F d R s₀} {L : Route t} {ι : Type}
variable {E : Base x d R} {T : Ports E t} {P₀ : Tape} {D₀ : Receiver t L P₀}
variable {Y : Engine E} {Z : PortBank T} {U : Lines Y D₀} {counter : Spectrum U.other}
variable {digit : ℕ → U.other.E} {J : Registers Z U counter digit}
variable {hR : 0 < R}
variable {oldModes : Amp → Unitary U.guides U.guides} {oldCount : Spectrum U.guides}

private theorem guideFock_vacuum_pair {H : Hilbert} {I : Set ℕ} (Q : GuideFock H I)
    (h : Packet) (hh : MemLp h 2 (modes I)) : ⟪Q.exponential h,Q.vacuum⟫_ℂ = 1 := by
  have hzero := Q.coherent (0 : Packet) (MemLp.zero' (μ := modes I))
  unfold GuideFock.vacuum
  rw [← (Q.inner (Q.exponential h) (Q.exponential 0)).tsum_eq, tsum_eq_single (0 : ℕ)]
  · unfold sectorPair
    trans ∫ (_ : QG.Canonical.OldExchange.Sector 0), (1 : ℂ) ∂momenta I 0
    · apply integral_congr_ae
      filter_upwards [Q.coherent h hh 0, hzero 0] with p hp hq
      simp [hp, hq]
    · calc
        _ = (∫ p : QG.Canonical.OldExchange.Sector 0, ∏ i, (fun _ : QG.Canonical.OldExchange.Mode => (1 : ℂ)) (p i)
            ∂momenta I 0) := by simp
        _ = _ := by
          let : SigmaFinite (modes I) := by unfold modes; infer_instance
          exact (integral_fintype_prod_eq_prod (μ := fun _ : Fin 0 => modes I)
            (fun _ _ => (1 : ℂ))).trans (by simp)
  · intro n hn
    apply integral_eq_zero_of_ae
    filter_upwards [hzero n] with p hp
    have hprod : (∏ i : Fin n, (0 : Packet) (p i)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ (⟨0, Nat.pos_of_ne_zero hn⟩ : Fin n)) rfl
    rw [hp, hprod, zero_div, mul_zero, Pi.zero_apply]

/-- The full zero occupation is precisely the vacuum in the original
fresh Fock space, independent of the receiver dates. -/
theorem flightReceiverGuideRow_vacuum (G₀ : Guides U oldModes oldCount)
    (hR : 0 < R) (hgap : 1 < guideWidth d R * gap d R) (dates : t.Port → ℝ) :
    (flightReceiverGuideRow G₀ dates (fun _ _ => 0) hR hgap).fresh = G₀.freshFock.vacuum := by
  let Q := G₀.freshFock
  let B := flightReceiverGuideRow G₀ dates (fun _ _ => 0) hR hgap
  let T := fun h : {h : Packet // MemLp h 2 (modes (range G₀.freshLine))} => Q.exponential h.val
  have ht : Total T := by
    apply (totalSpan _).2
    have he : range T = Q.exponential '' {h | MemLp h 2 (modes (range G₀.freshLine))} := by
      ext z
      exact ⟨fun ⟨⟨h,hh⟩,hz⟩ => ⟨h,hh,hz⟩, fun ⟨h,hh,hz⟩ => ⟨⟨h,hh⟩,hz⟩⟩
    rw [he]
    exact Q.dense
  apply eqByTotal ht
  rintro ⟨h,hh⟩
  change ⟪Q.exponential h,B.fresh⟫_ℂ = ⟪Q.exponential h,Q.vacuum⟫_ℂ
  rw [flightReceiverGuideRow_coherent G₀ dates (fun _ _ => 0) hR hgap h hh, guideFock_vacuum_pair Q h hh]
  simp [flightReceiverGuideCoeff]

/-- A blank reached label uses the old guide vector from admission
with the original empty fresh carrier and the literal digit. -/
theorem reachedReceiverSpectator_blank (G₀ : Guides U oldModes oldCount)
    (hgap : 1 < guideWidth d R * gap d R) (old : G₀.old.E) (rest : J.rest.E)
    (dates : t.Port → ℝ) (z : ReachedPacketLabel t ι) (hc : ∀ u, z.guideCount u = 0) :
    reachedReceiverSpectator (hR := hR) G₀ hgap (fun _ _ => 0) old rest dates z =
      J.slots.V z.digit (J.split.pair (G₀.split.pair old G₀.freshFock.vacuum) rest) := by
  have he : z.receiverWord (fun _ _ => 0) = fun _ _ => 0 := by
    funext u m
    simp [ReachedPacketLabel.receiverWord, hc]
  unfold reachedReceiverSpectator FlightFreshGuideWave.physical
  rw [he, flightReceiverGuideRow_vacuum]

end QG.Scalar.Records
