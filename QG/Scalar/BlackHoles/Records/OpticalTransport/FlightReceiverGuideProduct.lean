import QG.Scalar.BlackHoles.Records.OpticalTransport.FlightReceiverGuideBasis
import QG.Scalar.BlackHoles.Records.OpticalTransport.FlightFreshGuideProduct

/-! Native normalized packet rows for the actual receiver's full mode list. -/

noncomputable section
open Set MeasureTheory
open scoped Classical ComplexConjugate

namespace QG.Scalar.Records

open ScalarModel hiding Sector
open ScalarModel.Null ScalarModel.BH ScalarModel.BH.Driven ScalarModel.RecordTape
open QG.Canonical.OldExchange hiding Mode
open QG.Canonical.GuideOffset (Mode)

variable {c : Constants} {x : Realized c} {F : Barrier} {d : Mesh} {R : ℝ}
variable {s₀ : ℕ} {t : Schedule F d R s₀} {L : Route t}
variable {E : Base x d R} {P : Tape} {D₀ : Receiver t L P}
variable {Y : Engine E} {U : Lines Y D₀}
variable {oldModes : Amp → Unitary U.guides U.guides} {oldCount : Spectrum U.guides}

abbrev FlightReceiverGuideWord (t : Schedule F d R s₀) := t.Port → Mode R → ℕ

/-- Forget only the multiplicities of the individual nonzero modes. -/
def FlightReceiverGuideWord.counts (n : FlightReceiverGuideWord t) : FlightGuideWord t :=
  fun u => (n u 0, ∑ m ∈ Finset.univ.erase 0, n u m)

@[simp] theorem FlightReceiverGuideWord.degree_counts (n : FlightReceiverGuideWord t) (u : t.Port) :
    n.counts.degree u = ∑ m, n u m := by
  unfold FlightGuideWord.degree FlightReceiverGuideWord.counts
  rw [add_comm, Finset.sum_erase_add _ _ (Finset.mem_univ _)]

abbrev FlightReceiverGuideWord.Slots (n : FlightReceiverGuideWord t) :=
  Σ j : t.Port × Mode R, Fin (n j.1 j.2)

def FlightReceiverGuideWord.slotEquiv (n : FlightReceiverGuideWord t) :
    Fin n.counts.totalDegree ≃ n.Slots :=
  (Fintype.equivFinOfCardEq (by
    simp [FlightGuideWord.totalDegree, Fintype.card_sigma, Fintype.sum_prod_type])).symm

def flightReceiverGuidePacket (A : Guides U oldModes oldCount) (dates : t.Port → ℝ)
    (n : FlightReceiverGuideWord t) (i : Fin n.counts.totalDegree) : Packet :=
  let j := (n.slotEquiv i).1
  insertLine (A.freshLine j.1) (D₀.G j.1 j.2 (dates j.1))

variable (A : Guides U oldModes oldCount) (dates : t.Port → ℝ) (n : FlightReceiverGuideWord t)
variable (hR : 0 < R) (hgap : 1 < guideWidth d R * gap d R)

private theorem receiverGuidePacket_measurable (hR : 0 < R)
    (hgap : 1 < guideWidth d R * gap d R) (i : Fin n.counts.totalDegree) :
    Measurable (flightReceiverGuidePacket A dates n i) :=
  insertLine_measurable _
    ((((flightReceiverGuideMode D₀ hR hgap _ _).1 _).1 0).continuous.measurable)

theorem receiverGuidePacket_memLp (i : Fin n.counts.totalDegree) :
    MemLp (flightReceiverGuidePacket A dates n i) 2 (modes (range A.freshLine)) :=
  insertLine_memLp (mem_range_self _) (A.freshBand _ _ _).1

private theorem receiverGuideLineCount (u : t.Port) (σ : Equiv.Perm (Fin n.counts.totalDegree))
    (p : Sector n.counts.totalDegree) (hp : ∀ i, (p i).1 = A.freshLine (n.slotEquiv (σ i)).1.1) :
    freshGuideLineDegree (A.freshLine u) p = n.counts.degree u := by
  unfold freshGuideLineDegree
  rw [Finset.card_filter]
  calc
    _ = ∑ i, if (n.slotEquiv (σ i)).1.1 = u then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [hp i, A.freshLine.injective.eq_iff]
    _ = ∑ j : n.Slots, if j.1.1 = u then 1 else 0 :=
      Equiv.sum_comp (σ.trans n.slotEquiv) (fun j => if j.1.1 = u then 1 else 0)
    _ = n.counts.degree u := by
      rw [Fintype.sum_sigma, Fintype.sum_prod_type, FlightReceiverGuideWord.degree_counts]
      rw [Finset.sum_eq_single u]
      · simp
      · intro v _ hv
        simp [hv]
      · simp

private theorem receiverGuideProduct_lineSupport (u : t.Port) (p : Sector n.counts.totalDegree)
    (hp : freshGuideLineDegree (A.freshLine u) p ≠ n.counts.degree u) :
    freshGuideProduct (flightReceiverGuidePacket A dates n) p = 0 := by
  apply Finset.sum_eq_zero
  intro σ _
  by_contra h
  apply hp
  apply receiverGuideLineCount A n u σ p
  intro i
  have hi := Finset.prod_ne_zero_iff.mp h i (Finset.mem_univ i)
  by_contra he
  exact hi (by simp [flightReceiverGuidePacket, insertLine, he])

def receiverGuideMultiplicity : ℝ :=
  ∏ j : t.Port × Mode R, ((n j.1 j.2).factorial : ℝ)

/-- Keep every occupation of the installed mode list on its own original
fresh line, with one inverse square-root factorial for each multiplicity. -/
def flightReceiverGuideRow : FlightFreshGuideWave A n.counts where
  wave := (Real.sqrt (n.counts.totalDegree.factorial * receiverGuideMultiplicity n) : ℂ)⁻¹ •
    freshGuideProduct (flightReceiverGuidePacket A dates n)
  symmetric := by
    constructor
    · exact (freshGuideProduct_mem _ (receiverGuidePacket_measurable A dates n hR hgap)
        (receiverGuidePacket_memLp A dates n)).const_smul _
    · intro σ
      exact ae_of_all _ fun p => congrArg
        (fun z : ℂ => (Real.sqrt (n.counts.totalDegree.factorial * receiverGuideMultiplicity n) : ℂ)⁻¹ • z)
        (freshGuideProduct_perm _ p σ)
  lineSupport u := ae_of_all _ fun p hp => by
    rw [Pi.smul_apply, receiverGuideProduct_lineSupport A dates n u p hp, smul_zero]

theorem receiverGuideSlot_card (j : t.Port × Mode R) :
    Fintype.card {i : Fin n.counts.totalDegree // (n.slotEquiv i).1 = j} = n j.1 j.2 := by
  let f := fun s : n.Slots => if s.1 = j then 1 else (0 : ℕ)
  rw [Fintype.card_subtype, Finset.card_filter]
  change (∑ i, f (n.slotEquiv i)) = _
  rw [Equiv.sum_comp n.slotEquiv f, Fintype.sum_sigma, Finset.sum_eq_single j]
  · simp [f]
  · intro v _ hv
    simp [f, hv]
  · simp

theorem receiverGuidePacket_gram (hR : 0 < R)
    (hgap : 1 < guideWidth d R * gap d R) (i k : Fin n.counts.totalDegree) :
    pair (range A.freshLine) (flightReceiverGuidePacket A dates n i) (flightReceiverGuidePacket A dates n k) =
      if (n.slotEquiv i).1 = (n.slotEquiv k).1 then 1 else 0 := by
  let j := (n.slotEquiv i).1
  let l := (n.slotEquiv k).1
  change pair _ (insertLine (A.freshLine j.1) (D₀.G j.1 j.2 (dates j.1)))
    (insertLine (A.freshLine l.1) (D₀.G l.1 l.2 (dates l.1))) = if j = l then 1 else 0
  by_cases he : j.1 = l.1
  · rw [show A.freshLine l.1 = A.freshLine j.1 from congrArg A.freshLine he.symm]
    rw [insertLine_pair_of_positiveBand (mem_range_self (f := A.freshLine) j.1)
      ((flightReceiverGuideMode D₀ hR hgap j.1 (dates j.1)).1 j.2)
      ((flightReceiverGuideMode D₀ hR hgap l.1 (dates l.1)).1 l.2)]
    rw [← he, (D₀.basis j.1 (dates j.1)).2.1]
    simp only [Prod.ext_iff, he, true_and]
  · rw [insertLine_pair_ne _ (fun h => he (A.freshLine.injective h)),
      ite_eq_right (fun h => he (congrArg Prod.fst h))]


end QG.Scalar.Records
