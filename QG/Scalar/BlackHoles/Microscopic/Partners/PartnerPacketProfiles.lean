import QG.Scalar.BlackHoles.Microscopic.Partners.PartnerPacketSigns
import QG.Canonical.BlackHoles.PartnerCode

/-! Each nonzero scalar sector contains exactly one particle from
each prescribed port of the physical sign layout. -/

noncomputable section

open MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical QG.Canonical.PartnerPorts
open scoped Classical

namespace QG.Scalar.Microscopic

open private occupationList occupationWave_representatives wave_sum_support from QG.Scalar.BlackHoles.Microscopic.Partners.VisitOccupationWave
open private wordAtSlot wordAtSlot_length allSlotModes allSlotModes_valid allSlotModes_orthonormal
  from QG.Scalar.BlackHoles.Microscopic.Partners.PartnerPacketOccupation
open private occupiedVector encodedWord AngularWord from QG.Scalar.BlackHoles.Microscopic.Partners.PartnerSignedPackets
open private encodedOccupation_number portRoles_count from QG.Scalar.BlackHoles.Microscopic.Partners.PartnerPacketSigns
open private portRoles lineList_roles portRoles_nodup from QG.Scalar.BlackHoles.Microscopic.Partners.PartnerPortLayout
open private signedColumn from QG.Scalar.BlackHoles.Microscopic.Partners.PartnerPacketFrames

variable {c : Constants} (x : Realized c) (H : Harmonics)
variable {s : IdleLaw.Setting} (d : Mesh s) (hs : 0 < spacing s)
variable (g : PartnerPortIntegers s) {pairs code : ℕ} (hp : 0 < pairs)
  (hc : code < (codeBase s) ^ pairs) (hg : PartnerPortScales g)

local notation "L" => partnerPortLayout g hp hc

private theorem partnerOccupationVector_count (n : ℤ) (v : VisitSlotWord) (m : ℕ) :
    ∀ᵐ k ∂volume, ∀ a, x.F.wave m (partnerOccupationVector x H d hs n v) k a ≠ 0 →
      m = v.val.sum (fun _ j => j) := by
  by_cases hm : m = v.val.sum (fun _ j => j)
  · exact ae_of_all _ fun _ _ _ => hm
  · have hn : m ≠ (occupationList (wordAtSlot n v)).length := by
      rwa [wordAtSlot_length]
    have hzero := (occupationWave_representatives (visitSectors x) (allSlotModes (c := c) H d)
      (allSlotModes_valid (c := c) H d hs) (allSlotModes_orthonormal (c := c) H d hs) _).2 m hn
    filter_upwards [hzero] with k hk a ha
    apply False.elim
    exact ha (congrFun hk a)

include hg in
private theorem occupiedVector_profile (n : ℤ) (a : PartnerFrame.Signs)
    (v : AngularWord g hp hc) (σ : Equiv.Perm (Fin 3)) (m : ℕ) :
    ∀ᵐ k ∂volume, ∀ b, x.F.wave m (occupiedVector x H d hs g hp hc n a v σ) k b ≠ 0 →
      (∀ j, b j = sc) ∧ PartnerCode.Profile d ((L).lineList a) (fun j => frequency c (k j)) := by
  let w := encodedWord g hp hc a v σ
  let lines := (L).lineList a
  have hw := partnerOccupationVector_support x H d hs n w
    (fun i hi => partnerEncodedWord_scalar g hp hc a v.property σ i hi) m
  have hn := partnerOccupationVector_count x H d hs n w m
  filter_upwards [hw,hn] with k hk hn b hb
  obtain ⟨hlegs,hused⟩ := hk b hb
  have he : lines.length = m := by
    rw [hn b hb, encodedOccupation_number g hp hc, ← portRoles_count a.2]
    change ((L).lineList a).length = _
    rw [lineList_roles, List.length_map, List.toFinset_card_of_nodup]
    exact portRoles_nodup pairs a.2
  have hport (j : Fin lines.length) : ∃ i, frequency c (k i) ∈ portBand d (lines.get j) := by
    obtain ⟨p,hp'⟩ := partnerEncodedWord_present g hp hc a v.property σ (List.get_mem lines j)
    apply hused (p,lines.get j)
    apply Finsupp.mem_support_iff.mpr
    change (L).encode a v.val σ (p,lines.get j) ≠ 0
    rw [hp' p, ite_eq_left rfl]
    exact one_ne_zero
  choose f hf using hport
  have hfinj : Function.Injective f := by
    intro i j hij
    by_contra hne
    have hne' : lines.get i ≠ lines.get j :=
      fun he' => hne ((partnerPortLayout_nodup g hp hc a).injective_get he')
    have hi := partnerPortLayout_line_mem g hp hc a (List.get_mem lines i)
    have hj := partnerPortLayout_line_mem g hp hc a (List.get_mem lines j)
    have hsep := (partnerPortLayout_separated g hp hc d hg hi hj hne').1
    exact Set.disjoint_left.mp hsep (hf i) (by rw [hij]; exact hf j)
  have hbij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).2
    ⟨hfinj, by simp [he]⟩
  exact ⟨fun j => (hlegs j).1, Equiv.ofBijective f hbij, hf⟩

include hg in
private theorem signedVector_profile (n : ℤ) (a : PartnerFrame.Signs)
    (v : AngularWord g hp hc) (m : ℕ) :
    ∀ᵐ k ∂volume, ∀ b, x.F.wave m (partnerSignedVector x H d hs g hp hc n a v) k b ≠ 0 →
      (∀ j, b j = sc) ∧ PartnerCode.Profile d ((L).lineList a) (fun j => frequency c (k j)) := by
  by_cases ha : a.1 = true
  · rw [partnerSignedVector, ite_eq_left ha]
    exact wave_sum_support (visitSectors x) Finset.univ _ partnerSignWeight _
      fun σ _ => occupiedVector_profile x H d hs g hp hc hg n a v σ m
  · rw [partnerSignedVector, ite_eq_right ha]
    exact occupiedVector_profile x H d hs g hp hc hg n a v 1 m

variable {μ : Measure Mat3} {D : PartnerFrame.Data s μ}
variable (angle : Fin D.n → IdleLaw.Word →₀ ℂ)
variable (hangle : ∀ j v, v ∈ (angle j).support → (partnerPortLayout g hp hc).angularWord v)

include hangle hg in
/-- The exact port assignment appears in the original symmetric wave
of every nonzero angular packet component. -/
theorem partnerFramePacket_profile (n : ℤ) (j : D.Index) (m : ℕ) :
    ∀ᵐ k ∂volume, ∀ b, x.F.wave m (partnerFramePacket x H d hs g hp hc angle n j) k b ≠ 0 →
      (∀ i, b i = sc) ∧ PartnerCode.Profile d ((L).lineList j.2) (fun i => frequency c (k i)) := by
  unfold partnerFramePacket Finsupp.sum
  exact wave_sum_support (visitSectors x) (angle j.1).support _ (angle j.1) _ fun v hv => by
    rw [signedColumn, dite_eq_left (hangle j.1 v hv)]
    exact signedVector_profile x H d hs g hp hc hg n j.2 _ m

end QG.Scalar.Microscopic
