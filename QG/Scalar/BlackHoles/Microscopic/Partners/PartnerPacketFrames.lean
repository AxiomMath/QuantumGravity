import QG.Scalar.BlackHoles.Microscopic.Partners.PartnerSignedPackets
import QG.Scalar.BlackHoles.Microscopic.Partners.PartnerRotorSpan

/-! Superpose the physical signed word vectors with the actual
angular-frame coefficients. -/

noncomputable section

open MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical QG.Canonical.PartnerPorts
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Microscopic

variable {c : Constants} (x : Realized c) (H : Harmonics)
variable {s : IdleLaw.Setting} (d : Mesh s) (hs : 0 < spacing s)
variable (g : PartnerPortIntegers s) {pairs code : ℕ} (hp : 0 < pairs)
  (hc : code < (codeBase s) ^ pairs)

local notation "L" => partnerPortLayout g hp hc

private def signedColumn (n : ℤ) (a : PartnerFrame.Signs) (v : IdleLaw.Word) : x.H.E :=
  if h : (L).angularWord v then partnerSignedVector x H d hs g hp hc n a ⟨v,h⟩ else 0

variable {μ : Measure Mat3} {D : PartnerFrame.Data s μ}
variable (angle : Fin D.n → IdleLaw.Word →₀ ℂ)
variable (hangle : ∀ j v, v ∈ (angle j).support → (partnerPortLayout g hp hc).angularWord v)
variable (hgram : ∀ i j, (angle i).sum (fun v z => conj z * angle j v) = if i = j then 1 else 0)

/-- Use the finite angular coefficient column on the actual occupation
vectors of each signed encoding and slot. -/
def partnerFramePacket (n : ℤ) (j : D.Index) : x.H.E :=
  (angle j.1).sum fun v z => z • signedColumn x H d hs g hp hc n j.2 v

include hangle in
theorem partnerFramePacket_expansion (n : ℤ) (j : D.Index) {f : Amp} (hf : Amplitude f) :
    ⟪x.F.expVec f, partnerFramePacket x H d hs g hp hc angle n j⟫_ℂ =
      (angle j.1).sum fun v z => z * signedOverlap L c H d n j.2 v f := by
  unfold partnerFramePacket Finsupp.sum
  simp only [inner_sum, inner_smul_right]
  apply Finset.sum_congr rfl
  intro v hv
  rw [signedColumn, dite_eq_left (hangle j.1 v hv),
    partnerSignedVector_coherent x H d hs g hp hc n j.2 _ hf]

include hangle in
private theorem signedColumn_packet_inner (n : ℤ) (i j : D.Index) (v : IdleLaw.Word)
    (hv : v ∈ (angle i.1).support) :
    ⟪signedColumn x H d hs g hp hc n i.2 v, partnerFramePacket x H d hs g hp hc angle n j⟫_ℂ =
      if i.2 = j.2 then angle j.1 v else 0 := by
  unfold partnerFramePacket Finsupp.sum
  simp only [inner_sum, inner_smul_right]
  have term (w : IdleLaw.Word) (hw : w ∈ (angle j.1).support) :
      ⟪signedColumn x H d hs g hp hc n i.2 v, signedColumn x H d hs g hp hc n j.2 w⟫_ℂ =
        if i.2 = j.2 ∧ v = w then 1 else 0 := by
    rw [signedColumn, signedColumn, dite_eq_left (hangle i.1 v hv),
      dite_eq_left (hangle j.1 w hw), partnerSignedVector_inner]
    simp only [Subtype.mk.injEq]
  by_cases hij : i.2 = j.2
  · rw [ite_eq_left hij]
    by_cases hm : v ∈ (angle j.1).support
    · rw [Finset.sum_eq_single_of_mem v hm]
      · rw [term v hm, ite_eq_left ⟨hij,rfl⟩, mul_one]
      · intro w hw hwv
        rw [term w hw, ite_eq_right (fun h => hwv h.2.symm), mul_zero]
    · rw [Finsupp.notMem_support_iff.mp hm]
      exact Finset.sum_eq_zero fun w hw => by
        have hne : ¬ (i.2 = j.2 ∧ v = w) := fun h => hm (h.2.symm ▸ hw)
        rw [term w hw, ite_eq_right hne, mul_zero]
  · rw [ite_eq_right hij]
    exact Finset.sum_eq_zero fun w hw => by rw [term w hw, ite_eq_right (fun h => hij h.1), mul_zero]

include hangle hgram in
theorem partnerFramePacket_inner (n : ℤ) (i j : D.Index) :
    ⟪partnerFramePacket x H d hs g hp hc angle n i,
      partnerFramePacket x H d hs g hp hc angle n j⟫_ℂ = if i = j then 1 else 0 := by
  conv_lhs => rw [partnerFramePacket, Finsupp.sum, sum_inner]
  have he :
      (∑ v ∈ (angle i.1).support,
        ⟪angle i.1 v • signedColumn x H d hs g hp hc n i.2 v,
          partnerFramePacket x H d hs g hp hc angle n j⟫_ℂ) =
      if i.2 = j.2 then (angle i.1).sum (fun v z => conj z * angle j.1 v) else 0 := by
    simp only [inner_smul_left]
    by_cases hij : i.2 = j.2
    · rw [ite_eq_left hij]
      exact Finset.sum_congr rfl fun v hv => by
        rw [signedColumn_packet_inner x H d hs g hp hc angle hangle n i j v hv, ite_eq_left hij]
    · rw [ite_eq_right hij]
      exact Finset.sum_eq_zero fun v hv => by
        rw [signedColumn_packet_inner x H d hs g hp hc angle hangle n i j v hv, ite_eq_right hij, mul_zero]
  rw [he, hgram]
  by_cases h₁ : i.1 = j.1 <;> by_cases h₂ : i.2 = j.2 <;> simp [Prod.ext_iff, h₁,h₂]

include hangle in
theorem partnerFramePacket_slots {n m : ℤ} (h : n ≠ m) (i j : D.Index) :
    ⟪partnerFramePacket x H d hs g hp hc angle n i,
      partnerFramePacket x H d hs g hp hc angle m j⟫_ℂ = 0 := by
  unfold partnerFramePacket Finsupp.sum
  rw [sum_inner]
  simp only [inner_smul_left, inner_sum, inner_smul_right]
  apply Finset.sum_eq_zero
  intro u hu
  rw [signedColumn, dite_eq_left (hangle i.1 u hu)]
  apply Finset.sum_eq_zero
  intro v hv
  rw [signedColumn, dite_eq_left (hangle j.1 v hv),
    partnerSignedVector_separate x H d hs g hp hc h, mul_zero, mul_zero]


open private wave_sum_support from QG.Scalar.BlackHoles.Microscopic.Partners.VisitOccupationWave
open private PacketSupport from QG.Scalar.BlackHoles.Microscopic.Partners.PartnerSignedPackets

include hangle in
/-- Every nonzero field coefficient is supported on the prescribed
scalar bands and contains the distinguished top port. -/
theorem partnerFramePacket_support (n : ℤ) (j : D.Index) (m : ℕ) :
    ∀ᵐ k ∂volume, ∀ b, x.F.wave m (partnerFramePacket x H d hs g hp hc angle n j) k b ≠ 0 →
      PacketSupport (c := c) d g hp hc k b := by
  unfold partnerFramePacket Finsupp.sum
  exact wave_sum_support (visitSectors x) (angle j.1).support _ (angle j.1) _ fun v hv => by
    rw [signedColumn, dite_eq_left (hangle j.1 v hv)]
    exact partnerSignedVector_support x H d hs g hp hc n j.2 _ m

end QG.Scalar.Microscopic
