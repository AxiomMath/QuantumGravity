import QG.Scalar.BlackHoles.Microscopic.Partners.VisitPortModes
import QG.Scalar.BlackHoles.Microscopic.Partners.VisitOccupationWave
import QG.Canonical.BlackHoles.PartnerPorts
import QG.Scalar.BlackHoles.Binding.PrivateRegisters.RowSign

/-! Put each encoded word in the actual Fock space using a single
orthonormal family covering all integer slots. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Microscopic

variable {c : Constants} (x : Realized c) (H : Harmonics)
variable {s : IdleLaw.Setting} (d : Mesh s) (hs : 0 < spacing s)

open private slotOccupation_zero slotOccupation positiveBinEmbedding occupationProduct occupationCoefficient from QG.Scalar.BlackHoles.Microscopic.Partners.VisitSlot
open private visit_length_pos port_support from QG.Scalar.BlackHoles.Microscopic.Partners.VisitPortModes
open private occupationList occupationList_get_mem from QG.Scalar.BlackHoles.Microscopic.Partners.VisitOccupationWave

private abbrev SlotBin := ℤ × VisitPositiveBin

private def allSlotModes (n : SlotBin) : Amp := IdleLaw.wave c H d n.2.val n.1

include hs in
private theorem allSlotModes_valid (n : SlotBin) : Amplitude (allSlotModes (c := c) H d n) :=
  visitWave_valid d hs c H n.2.val n.2.property n.1

include hs in
private theorem allSlotModes_orthonormal (n m : SlotBin) :
    pairAmp (allSlotModes (c := c) H d n) (allSlotModes (c := c) H d m) = if n = m then 1 else 0 := by
  have h := visitWave_orthonormal d hs c H n.2.val m.2.val n.2.property m.2.property n.1 m.1
  have he : n.2.val = m.2.val ∧ n.1 = m.1 ↔ n = m :=
    ⟨fun h => Prod.ext h.2 (Subtype.ext h.1),
      fun h => ⟨congrArg (fun i : SlotBin => i.2.val) h, congrArg Prod.fst h⟩⟩
  simpa only [allSlotModes, he] using h

private def slotBinEmbedding (n : ℤ) : VisitPositiveBin ↪ SlotBin :=
  ⟨fun a => (n,a), fun _ _ h => congrArg Prod.snd h⟩

private def wordAtSlot (n : ℤ) (ν : VisitSlotWord) : SlotBin →₀ ℕ :=
  (visitPositiveOccupation ν).embDomain (slotBinEmbedding n)

/-- A pure occupation of the physical positive bins in an integer
slot, with the vacuum on all remaining modes. -/
def partnerOccupationVector (n : ℤ) (ν : VisitSlotWord) : x.H.E :=
  visitOccupationVector (visitSectors x) (allSlotModes (c := c) H d) (allSlotModes_valid (c := c) H d hs)
    (allSlotModes_orthonormal (c := c) H d hs) (wordAtSlot n ν)

private theorem wordAtSlot_injective (n : ℤ) : Function.Injective (wordAtSlot n) :=
  (Finsupp.embDomain_injective (slotBinEmbedding n)).comp (visitPositiveOccupation.injective)

private theorem wordAtSlot_ne_of_nonzero {n m : ℤ} (h : n ≠ m) {ν η : VisitSlotWord}
    (hn : ν.val ≠ 0) : wordAtSlot n ν ≠ wordAtSlot m η := by
  have hn' : visitPositiveOccupation ν ≠ 0 := by
    intro hz
    exact hn (congrArg Subtype.val (visitPositiveOccupation.injective (hz.trans slotOccupation_zero.symm)))
  obtain ⟨a,ha⟩ := Finsupp.support_nonempty_iff.mpr hn'
  have hna : (n,a) ∉ Set.range (slotBinEmbedding m) :=
    fun ⟨_,he⟩ => h (congrArg Prod.fst he).symm
  intro h'
  have hh := congrArg (fun k : SlotBin →₀ ℕ => k (n,a)) h'
  change (visitPositiveOccupation ν).embDomain (slotBinEmbedding n) ((slotBinEmbedding n) a) =
    (visitPositiveOccupation η).embDomain (slotBinEmbedding m) (n,a) at hh
  rw [Finsupp.embDomain_apply_self, Finsupp.embDomain_of_notMem_range _ _ _ hna] at hh
  exact (Finsupp.mem_support_iff.mp ha) hh

theorem partnerOccupationVector_inner (n : ℤ) (ν η : VisitSlotWord) :
    ⟪partnerOccupationVector x H d hs n ν, partnerOccupationVector x H d hs n η⟫_ℂ =
      if ν = η then 1 else 0 := by
  rw [partnerOccupationVector, partnerOccupationVector, visitOccupationVector_inner]
  simp only [(wordAtSlot_injective n).eq_iff]

theorem partnerOccupationVector_separate {n m : ℤ} (h : n ≠ m)
    (ν η : VisitSlotWord) (hn : ν.val ≠ 0) :
    ⟪partnerOccupationVector x H d hs n ν, partnerOccupationVector x H d hs m η⟫_ℂ = 0 := by
  rw [partnerOccupationVector, partnerOccupationVector, visitOccupationVector_inner,
    ite_eq_right (wordAtSlot_ne_of_nonzero h hn)]

theorem partnerOccupationVector_coherent (n : ℤ) (ν : VisitSlotWord) (f : Amp)
    (hf : Amplitude f) :
    ⟪x.F.expVec f, partnerOccupationVector x H d hs n ν⟫_ℂ =
      conj (PartnerPorts.wordOverlap c H d n ν.val f) := by
  rw [partnerOccupationVector, ← visitSectors_expVec x f hf]
  change ⟪(visitSectors x).expVec f, _⟫_ℂ = _
  rw [visitOccupationVector_coherent _ _ _ _ f hf]
  congr 1
  unfold visitOccupationCoefficient occupationProduct occupationCoefficient wordAtSlot PartnerPorts.wordOverlap
  rw [Finsupp.prod_embDomain]
  exact visitPositiveOccupation_prod ν (fun i => pairAmp (IdleLaw.wave c H d i n) f)

private theorem support_wordAtSlot (n : ℤ) (ν : VisitSlotWord) (i : SlotBin) :
    i ∈ (wordAtSlot n ν).support ↔ i.1 = n ∧ i.2.val ∈ ν.val.support := by
  rcases i with ⟨m,a⟩
  by_cases hm : m = n
  · subst m
    rw [Finsupp.mem_support_iff, Finsupp.mem_support_iff,
      show (n,a) = slotBinEmbedding n a from rfl, wordAtSlot, Finsupp.embDomain_apply_self]
    change (slotOccupation ν a ≠ 0) ↔ _ ∧ ν.val a.val ≠ 0
    change (ν.val.comapDomain positiveBinEmbedding positiveBinEmbedding.injective.injOn a ≠ 0) ↔ _
    rw [Finsupp.comapDomain_apply]
    rw [show positiveBinEmbedding a = a.val from rfl]
    simp only [true_and, show (slotBinEmbedding n a).1 = n from rfl]
  · rw [Finsupp.mem_support_iff, wordAtSlot, Finsupp.embDomain_of_notMem_range]
    · simp [hm]
    · exact fun ⟨b,hb⟩ => hm (congrArg Prod.fst hb).symm

private theorem band_of_slotWave {i : Bin} (hspec : i.1.type = .scalar)
    (n : ℤ) (k : Space3) (a : Component) (h : IdleLaw.wave c H d i n k a ≠ 0) :
    a = sc ∧ frequency c k ∈ PartnerPorts.portBand d i.2 := by
  have hL : ‖c.length • k‖ = frequency c k := by
    simp [frequency, norm_smul, abs_of_pos (visit_length_pos c)]
  refine ⟨?_,?_⟩
  · rcases a with a | a
    · exfalso
      exact h (by simp [IdleLaw.wave, dilate, mode, angularFiber, hspec])
    · cases a
      rfl
  · have hz : port d i.2 n (frequency c k) ≠ 0 := by
      intro hz
      exact h (by simp [IdleLaw.wave, dilate, mode, hL, hz])
    exact d.profile.2.2.1 (port_support d i.2 n (subset_tsupport _ hz))

/-- The pure scalar word occupies only its actual port bands, with a
particle in the designated band of every occupied frequency index. -/
theorem partnerOccupationVector_support (n : ℤ) (ν : VisitSlotWord)
    (hscalar : ∀ i ∈ ν.val.support, i.1.type = .scalar) (m : ℕ) :
    ∀ᵐ k ∂volume, ∀ a, x.F.wave m (partnerOccupationVector x H d hs n ν) k a ≠ 0 →
      (∀ j, a j = sc ∧ ∃ i ∈ ν.val.support,
        frequency c (k j) ∈ PartnerPorts.portBand d i.2) ∧
      ∀ i ∈ ν.val.support, ∃ j, frequency c (k j) ∈ PartnerPorts.portBand d i.2 := by
  apply visitOccupationVector_support (visitSectors x) (allSlotModes (c := c) H d)
    (allSlotModes_valid (c := c) H d hs) (allSlotModes_orthonormal (c := c) H d hs)
    (wordAtSlot n ν) _ _ m
  intro k a π h
  let list := occupationList (wordAtSlot n ν)
  have leg (j : Fin list.length) := support_wordAtSlot n ν (list.get j) |>.mp
    (occupationList_get_mem (wordAtSlot n ν) j)
  have read (j : Fin list.length) :=
    band_of_slotWave H d (hscalar (list.get j).2.val (leg j).2) (list.get j).1
      (k (π j)) (a (π j)) (h j)
  constructor
  · intro j
    obtain ⟨l,rfl⟩ := π.surjective j
    exact ⟨(read l).1,(list.get l).2.val,(leg l).2,(read l).2⟩
  · intro i hi
    let a : VisitPositiveBin := ⟨i,ν.property i hi⟩
    have hb : (n,a) ∈ list := by
      apply Multiset.mem_toList.mpr
      exact (Finsupp.mem_toMultiset _ _).mpr ((support_wordAtSlot n ν _).mpr ⟨rfl,hi⟩)
    obtain ⟨j,hj⟩ := List.mem_iff_get.mp hb
    refine ⟨π j,?_⟩
    simpa only [hj] using (read j).2


open private occupationWave_representatives from QG.Scalar.BlackHoles.Microscopic.Partners.VisitOccupationWave

private theorem emb_slotOccupation (ν : VisitSlotWord) :
    (slotOccupation ν).embDomain positiveBinEmbedding = ν.val :=
  congrArg Subtype.val (slotOccupation.left_inv ν)

private theorem wordAtSlot_length (n : ℤ) (ν : VisitSlotWord) :
    (occupationList (wordAtSlot n ν)).length = ν.val.sum (fun _ k => k) := by
  rw [occupationList, Multiset.length_toList, Finsupp.card_toMultiset, wordAtSlot, Finsupp.sum_embDomain]
  change (slotOccupation ν).sum (fun _ k => k) = _
  conv_rhs => rw [← emb_slotOccupation ν, Finsupp.sum_embDomain]

private theorem wordAtSlot_degreeProduct (n : ℤ) (ν : VisitSlotWord) :
    (wordAtSlot n ν).prod (fun i m => ((-1 : ℂ) ^ i.2.val.1.degree) ^ m) =
      ν.val.prod (fun i m => ((-1 : ℂ) ^ i.1.degree) ^ m) := by
  rw [wordAtSlot, Finsupp.prod_embDomain]
  change (slotOccupation ν).prod (fun i m => ((-1 : ℂ) ^ i.val.1.degree) ^ m) = _
  conv_rhs => rw [← emb_slotOccupation ν, Finsupp.prod_embDomain]
  rfl

/-- On a pure scalar occupation the installed sign is the original
number parity of that word. -/
theorem partnerOccupationVector_scalarSign (n : ℤ) (ν : VisitSlotWord)
    (hscalar : ∀ i ∈ ν.val.support, i.1.type = .scalar) :
    x.θ.boundary.symmetry.sign (partnerOccupationVector x H d hs n ν) =
      ((-1 : ℂ) ^ ν.val.sum (fun _ k => k)) • partnerOccupationVector x H d hs n ν := by
  let u := partnerOccupationVector x H d hs n ν
  let S := visitSectors x
  let E := x.θ.boundary.symmetry
  let a := wordAtSlot n ν
  have hz := (occupationWave_representatives S (allSlotModes (c := c) H d)
    (allSlotModes_valid (c := c) H d hs) (allSlotModes_orthonormal (c := c) H d hs) a).2
  apply S.ext
  intro m
  have hm := QG.Scalar.Binding.RowSign.wave_sign E m u
  have hsm := S.wave_smul m ((-1 : ℂ) ^ ν.val.sum (fun _ k => k)) u
  have hparts := partnerOccupationVector_support x H d hs n ν hscalar m
  by_cases he : m = (occupationList a).length
  · filter_upwards [hm,hsm,hparts] with k hk hsk hp
    funext σ
    change x.F.wave m (E.sign u) k σ = S.wave m (((-1 : ℂ) ^ ν.val.sum (fun _ k => k)) • u) k σ
    rw [hk σ, hsk]
    change QG.Scalar.Binding.RowSign.weight σ * x.F.wave m u k σ =
      ((-1 : ℂ) ^ ν.val.sum (fun _ k => k)) * x.F.wave m u k σ
    by_cases hzero : x.F.wave m u k σ = 0
    · rw [hzero, mul_zero, mul_zero]
    · have hsc (j : Fin m) := ((hp σ hzero).1 j).1
      congr 1
      rw [QG.Scalar.Binding.RowSign.weight]
      simp only [hsc, ite_true, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [he]
      exact congrArg (fun k : ℕ => (-1 : ℂ) ^ k) (wordAtSlot_length n ν)
  · filter_upwards [hm,hsm,hz m he] with k hk hsk hzero
    funext σ
    change x.F.wave m (E.sign u) k σ = S.wave m (((-1 : ℂ) ^ ν.val.sum (fun _ k => k)) • u) k σ
    rw [hk σ, hsk]
    change QG.Scalar.Binding.RowSign.weight σ * S.wave m u k σ =
      ((-1 : ℂ) ^ ν.val.sum (fun _ k => k)) * S.wave m u k σ
    change S.wave m u k = (0 : Sector m) k at hzero
    rw [hzero]
    simp

private theorem scalarSlotMode_invert {i : Bin} (hi : i.1.type = .scalar)
    (n : ℤ) (k : Space3) (a : Component) : IdleLaw.wave c H d i n (-k) a =
      ((-1 : ℂ) ^ i.1.degree) * IdleLaw.wave c H d i n k a := by
  have hneg : H.atMode i.1 (- (‖c.length • k‖⁻¹ • (c.length • k))) =
      (-1 : ℝ) ^ i.1.degree * H.atMode i.1 (‖c.length • k‖⁻¹ • (c.length • k)) := by
    simpa only [Harmonics.atMode, neg_one_smul] using
      H.homogeneous i.1.degree i.1.component (-1) (‖c.length • k‖⁻¹ • (c.length • k))
  rcases a with a | a
  · simp [IdleLaw.wave, dilate, mode, angularFiber, hi]
  · simp only [IdleLaw.wave, dilate, mode, angularFiber, hi, ite_true, Sum.elim_inr, smul_neg,
      norm_neg, hneg, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one]
    ring

/-- Inversion of physical momenta reads the total spherical degree of
the scalar occupation with its actual bin multiplicities. -/
theorem partnerOccupationVector_spatialSign (n : ℤ) (ν : VisitSlotWord)
    (hscalar : ∀ i ∈ ν.val.support, i.1.type = .scalar) (m : ℕ) :
    ∀ᵐ k ∂volume, ∀ a, x.F.wave m (partnerOccupationVector x H d hs n ν) (-k) a =
      (ν.val.prod (fun i j => ((-1 : ℂ) ^ i.1.degree) ^ j)) *
        x.F.wave m (partnerOccupationVector x H d hs n ν) k a := by
  rw [← wordAtSlot_degreeProduct n ν]
  exact visitOccupationVector_invert (visitSectors x) (allSlotModes (c := c) H d)
    (allSlotModes_valid (c := c) H d hs) (allSlotModes_orthonormal (c := c) H d hs)
    (wordAtSlot n ν) _ (fun i hi => scalarSlotMode_invert H d
      (hscalar _ ((support_wordAtSlot n ν i).mp hi).2) i.1) m

end QG.Scalar.Microscopic
