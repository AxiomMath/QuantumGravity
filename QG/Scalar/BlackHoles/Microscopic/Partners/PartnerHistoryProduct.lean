import QG.Scalar.BlackHoles.Microscopic.Partners.PartnerPhysicalSplit
import QG.Scalar.BlackHoles.Microscopic.Partners.PartnerHistoryColumns
import QG.Witness.Apparatus

/-! Join an ordinary history and its reserved partner in the original field. -/

noncomputable section

open MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical QG.Boson QG.Recognition QG.Witness
open scoped Classical InnerProductSpace ComplexConjugate

namespace QG.Scalar.Microscopic

variable {c : Constants} {x : Realized c} {H : Harmonics} {F : Barrier}
variable {s : IdleLaw.Setting} {d : Mesh s} {μ : Measure Mat3}
variable {D : PartnerFrame.Data s μ} (P : PartnerPorts.Data x H F d D)
variable {K : Hilbert} (J : Split x.H x.H K)

private abbrev ordinary := PartnerSplit.ordinaryAmp P
private abbrev partner := PartnerSplit.partnerAmp P

private theorem partnerMerge_split (f g : Amp) :
    ordinary P ((ordinaryWaveProjection P).merge f g) = ordinary P f ∧
    partner P ((ordinaryWaveProjection P).merge f g) = partner P g := by
  unfold WaveProjection.merge
  rw [ordinaryWaveProjection_reject]
  change ordinary P (ordinary P f + partner P g) = _ ∧ partner P (ordinary P f + partner P g) = _
  constructor <;> funext k a <;> by_cases hk : k ∈ PartnerSplit.partnerMomenta P
  all_goals simp [ordinary, partner, PartnerSplit.ordinaryAmp, PartnerSplit.partnerAmp, hk]

private theorem partnerCoherent_total :
    Total (fun f : ValidAmp => x.F.expVec f.val) := by
  convert (visitSectors x).total using 1
  funext f
  exact (visitSectors_expVec x f.val f.property).symm

private theorem partnerCoherentPairs_total :
    Total (fun p : ValidAmp × ValidAmp => J.pair (x.F.expVec p.1.val) (x.F.expVec p.2.val)) := by
  apply (totalSpan _).mpr
  let S := Submodule.span ℂ
    (Set.range fun p : ValidAmp × ValidAmp => J.pair (x.F.expVec p.1.val) (x.F.expVec p.2.val))
  have extend (T : Between x.H K) (h : ∀ i : ValidAmp, T (x.F.expVec i.val) ∈ S.topologicalClosure)
      (a : x.H.E) : T a ∈ S.topologicalClosure := by
    have hm : Submodule.span ℂ (Set.range fun f : ValidAmp => x.F.expVec f.val) ≤
        S.topologicalClosure.comap T.toLinearMap := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact h i
    exact closure_minimal hm (S.isClosed_topologicalClosure.preimage T.continuous)
      ((totalSpan _).mp (partnerCoherent_total (x := x)) a)
  apply Dense.of_closure
  apply J.full.mono
  change Submodule.span ℂ {z | ∃ a b, z = J.pair a b} ≤ S.topologicalClosure
  apply Submodule.span_le.mpr
  rintro _ ⟨a,b,rfl⟩
  let right : x.H.E →ₗ[ℂ] K.E :=
    { toFun := J.pair a
      map_add' := fun y z => eqByTotal (pairTotal J) (fun p => by
        simp only [J.inner, inner_add_right, mul_add])
      map_smul' := fun c y => eqByTotal (pairTotal J) (fun p => by
        simp only [J.inner, RingHom.id_apply, inner_smul_right, mul_left_comm]) }
  let T : Between x.H K := right.mkContinuous ‖a‖ (fun y => le_of_eq (pairNorm J a y))
  refine extend T (fun j => ?_) b
  exact extend (pairWith J (x.F.expVec j.val))
    (fun i => S.le_topologicalClosure (Submodule.subset_span (Set.mem_range_self (i,j)))) a

/-- Carry the ordinary history and partner using the adjoint of the exact
frequency separation. -/
def partnerHistoryJoin (v w : x.H.E) : x.H.E :=
  mergeLift x.F J (ordinaryWaveProjection P) (J.pair v w)

theorem partnerHistoryJoin_coherent (v w : x.H.E) (f : Amp) (hf : Amplitude f) :
    ⟪x.F.expVec f, partnerHistoryJoin P J v w⟫_ℂ =
      ⟪x.F.expVec (ordinary P f),v⟫_ℂ * ⟪x.F.expVec (partner P f),w⟫_ℂ := by
  rw [partnerHistoryJoin, mergeLift, ContinuousLinearMap.adjoint_inner_right]
  change ⟪partnerFrequencySplit P J (x.F.expVec f), J.pair v w⟫_ℂ = _
  rw [partnerFrequencySplit_expVec P J f hf, J.inner]

/-- The recovered factors are the full ordinary history and partner when
each vector only uses its prescribed part of the frequency partition. -/
theorem partnerHistoryJoin_split (v w : x.H.E)
    (hv : ∀ f, Amplitude f → ⟪x.F.expVec (ordinary P f),v⟫_ℂ = ⟪x.F.expVec f,v⟫_ℂ)
    (hw : ∀ f, Amplitude f → ⟪x.F.expVec (partner P f),w⟫_ℂ = ⟪x.F.expVec f,w⟫_ℂ) :
    partnerFrequencySplit P J (partnerHistoryJoin P J v w) = J.pair v w := by
  apply eqByTotal (partnerCoherentPairs_total J)
  rintro ⟨f,g⟩
  change ⟪J.pair (x.F.expVec f.val) (x.F.expVec g.val),
    (splitLift x.F J (ordinaryWaveProjection P)).toContinuousLinearMap
      (partnerHistoryJoin P J v w)⟫_ℂ = _
  rw [← ContinuousLinearMap.adjoint_inner_left]
  change ⟪mergeLift x.F J (ordinaryWaveProjection P)
      (J.pair (x.F.expVec f.val) (x.F.expVec g.val)), partnerHistoryJoin P J v w⟫_ℂ = _
  rw [mergeLift_expVec _ _ _ f.property g.property, partnerHistoryJoin_coherent P J _ _ _
    ((ordinaryWaveProjection P).valid_merge f.property g.property), J.inner]
  rw [(partnerMerge_split P f.val g.val).1, (partnerMerge_split P f.val g.val).2,
    hv f.val f.property, hw g.val g.property]

private theorem ordinaryMode_pair (i : Bin) (n : ℤ) (f : Amp)
    (hsep : ∀ l ∈ P.lines, Disjoint (PartnerPorts.portBand d i.2) (PartnerPorts.portBand d l)) :
    pairAmp (IdleLaw.wave c H d i n) (ordinary P f) =
      pairAmp (IdleLaw.wave c H d i n) f := by
  have hlen : 0 < c.length := Real.sqrt_pos.2 (mul_pos c.gravity c.quantum)
  unfold pairAmp
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro k
  by_cases hk : k ∈ PartnerSplit.partnerMomenta P
  · obtain ⟨l, hl, hf⟩ := Set.mem_iUnion₂.mp hk
    have hb : frequency c k ∉ PartnerPorts.portBand d i.2 := fun hi =>
      Set.disjoint_left.mp (hsep l hl) hi hf
    have hp : port d i.2 n (frequency c k) = 0 := by
      have hrad : d.port ((frequency c k - IdleLaw.mass s i.2) / (2 * Real.pi / period d)) = 0 :=
        image_eq_zero_of_notMem_tsupport (fun h => hb (d.profile.2.2.1 h))
      simp [port, hrad]
    have hfreq : ‖c.length • k‖ = frequency c k := by
      simp [frequency, norm_smul, abs_of_pos hlen]
    simp [ordinary, PartnerSplit.ordinaryAmp, hk, IdleLaw.wave, dilate, mode, hfreq, hp]
  · simp [ordinary, PartnerSplit.ordinaryAmp, hk]

variable (hs : 0 < spacing s)

/-- Neither the partner-frequency removal nor its packet changes a
coefficient of the separated ordinary slots. -/
theorem physicalHistory_ordinary (N : ℕ) (u : ℕ → VisitSlotWord)
    (hu : ∀ j < N, PartnerWalk.disjointLines P (u j).val) (f : Amp) (hf : Amplitude f) :
    ⟪x.F.expVec (ordinary P f), physicalHistory x H d hs N u⟫_ℂ =
      ⟪x.F.expVec f, physicalHistory x H d hs N u⟫_ℂ := by
  rw [physicalHistory_coherent _ _ _ _ _ _ _ (PartnerSplit.ordinaryAmplitude P hf),
    physicalHistory_coherent _ _ _ _ _ _ _ hf]
  unfold PartnerHistory.ordinaryOverlap
  apply Finset.prod_congr rfl
  intro j hj
  congr 1
  apply Finsupp.prod_congr
  intro i hi
  rw [ordinaryMode_pair P i (-(j : ℤ)) f (hu j (Finset.mem_range.mp hj) i hi)]

/-- A fixed history with its partner inserted at the physical crossing
date. Both factors are recovered by the same stationary frequency split. -/
def physicalPartnerHistory (N : ℕ) (u : ℕ → VisitSlotWord) (a : ℕ) (j : D.Index) : x.H.E :=
  partnerHistoryJoin P J (physicalHistory x H d hs N u) (P.packet (-(a : ℤ)) j)

private theorem packetFrequency (a : ℕ) (j : D.Index) :
    ∀ n, ∀ᵐ k ∂volume, ∀ σ, x.F.wave n (P.packet (-(a : ℤ)) j) k σ ≠ 0 →
      ∀ l, k l ∈ PartnerSplit.partnerMomenta P := by
  intro n
  filter_upwards [P.support (-(a : ℤ)) j n] with k hk σ hσ l
  obtain ⟨b, hb, hf⟩ := ((hk σ hσ).1 l).2
  exact Set.mem_iUnion₂.mpr ⟨b, hb, hf⟩

theorem physicalPartnerHistory_product (N : ℕ) (u : ℕ → VisitSlotWord)
    (hu : ∀ j < N, PartnerWalk.disjointLines P (u j).val) (a : ℕ) (j : D.Index)
    (f : Amp) (hf : Amplitude f) :
    ⟪x.F.expVec f, physicalPartnerHistory P J hs N u a j⟫_ℂ =
    ⟪x.F.expVec f, physicalHistory x H d hs N u⟫_ℂ * ⟪x.F.expVec f, P.packet (-(a : ℤ)) j⟫_ℂ := by
  rw [physicalPartnerHistory, partnerHistoryJoin_coherent P J _ _ f hf,
    physicalHistory_ordinary P hs N u hu f hf, partnerFrequency_coherent P (packetFrequency P a j) hf]

theorem physicalPartnerHistory_split (N : ℕ) (u : ℕ → VisitSlotWord)
    (hu : ∀ j < N, PartnerWalk.disjointLines P (u j).val) (a : ℕ) (j : D.Index) :
    partnerFrequencySplit P J (physicalPartnerHistory P J hs N u a j) =
      J.pair (physicalHistory x H d hs N u) (P.packet (-(a : ℤ)) j) :=
  partnerHistoryJoin_split P J _ _ (physicalHistory_ordinary P hs N u hu)
    (fun _ hf => partnerFrequency_coherent P (packetFrequency P a j) hf)

end QG.Scalar.Microscopic
