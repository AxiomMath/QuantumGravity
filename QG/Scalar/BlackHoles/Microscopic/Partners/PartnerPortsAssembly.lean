import QG.Scalar.BlackHoles.Microscopic.Partners.PartnerPacketProfiles
import QG.Scalar.BlackHoles.Microscopic.Partners.PartnerPacketRotation
import QG.Scalar.BlackHoles.Microscopic.Partners.PartnerAngularNonvanishing
import QG.Scalar.BlackHoles.Barriers.Apertures.Scattering

/-! The rounded physical partner ports with the attained minimum
of their original whole-word transmissions. -/

noncomputable section

open MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical QG.Canonical.PartnerPorts
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Microscopic

variable {c : Constants} (x : Realized c) (H : Harmonics) (F : Barrier)
variable {s : IdleLaw.Setting} (d : Mesh s)
variable (g : PartnerPortIntegers s) {pairs code : ℕ} (hp : 0 < pairs)
  (hc : code < (codeBase s) ^ pairs) (h : PartnerPortScales g)
variable {μ : Measure Mat3} (D : PartnerFrame.Data s μ)
variable (angle : Fin D.n → IdleLaw.Word →₀ ℂ)
variable (hangle : ∀ j v, v ∈ (angle j).support → (partnerPortLayout g hp hc).angularWord v)
variable (hgram : ∀ i j, (angle i).sum (fun v z => conj z * angle j v) = if i = j then 1 else 0)

local notation "L" => partnerPortLayout g hp hc
local notation "U" => occupiedWords L D angle
local notation "P" => partnerFramePacket x H d h.spacing_pos g hp hc angle

include hgram in
private theorem physicalPartnerWords_nonempty : (U).Nonempty := by
  let j : Fin D.n := ⟨0,D.positive⟩
  have hj : (angle j).support.Nonempty := by
    by_contra! hz
    have hg := hgram j j
    rw [Finsupp.sum, hz, Finset.sum_empty, ite_eq_left rfl] at hg
    exact zero_ne_one hg
  obtain ⟨v,hv⟩ := hj
  let a : PartnerFrame.Signs := (false,false)
  exact ⟨(L).encode a v 1, Finset.mem_biUnion.mpr ⟨(j,a),Finset.mem_univ _,
    Finset.mem_biUnion.mpr ⟨v,hv,Finset.mem_image.mpr ⟨1,Finset.mem_univ _,rfl⟩⟩⟩⟩

include h hangle in
private theorem physicalPartnerWord_transmission {m : ℕ} (hm : crosses s m)
    {v : IdleLaw.Word} (hv : v ∈ U) : allTrigger F m v s ∈ Set.Icc (0 : ℝ) 1 := by
  have hsource : 0 < mass s m := (by unfold threshold r; positivity : 0 < threshold s).trans hm.1
  have hi (i : Bin) (hi : i ∈ v.support) : 0 < Γ F i.1.type i.1.degree (mass s m * mass s i.2) ∧
      Γ F i.1.type i.1.degree (mass s m * mass s i.2) ≤ 1 := by
    have hline := partnerEncodedWord_occupied_lines g hp hc D angle hangle hv hi
    have hb := (partnerPortLayout_integer_bounds g hp hc hline).1
    have hg := g.band_pos
    have hip : 0 < i.2 := by omega
    exact QG.Scalar.Barriers.transmission_bounds F i.1.high (mul_pos hsource
      (mul_pos (Nat.cast_pos.mpr hip) h.spacing_pos))
  unfold allTrigger Finsupp.prod
  exact ⟨(Finset.prod_pos fun i hi' => pow_pos (hi i hi').1 _).le,
    Finset.prod_le_one₀ (fun i hi' => pow_nonneg (hi i hi').1.le _)
      (fun i hi' => pow_le_one₀ (hi i hi').1.le (hi i hi').2)⟩

include hgram in
private def physicalPartnerTransmission (m : ℕ) : ℝ :=
  ((U).image (fun v => allTrigger F m v s)).min' ((physicalPartnerWords_nonempty g hp hc D angle hgram).image _)

include hgram in
private theorem physicalPartnerTransmission_minimum (m : ℕ) :
    IsLeast ((fun v => allTrigger F m v s) '' ↑U) (physicalPartnerTransmission F g hp hc D angle hgram m) := by
  let S := (U).image (fun v => allTrigger F m v s)
  have hS : S.Nonempty := (physicalPartnerWords_nonempty g hp hc D angle hgram).image _
  change IsLeast _ (S.min' hS)
  rw [← Finset.coe_image]
  exact ⟨Finset.min'_mem S hS, fun y hy => Finset.min'_le S y hy⟩

include hangle hgram in
/-- Construct the partner data once the physical covariance equations
have been obtained for these very same installed angular columns. -/
def physicalPartnerPortsOfCarries (hprice : mass s (partnerPortGridPrice g.band pairs) = d.partner)
    (hcarry : ∀ n, PartnerFrame.Carries D x (P n)) : PartnerPorts.Data x H F d D where
  C := partnerPortWindowConstant pairs
  large := partnerPortWindowConstant_gt_one pairs
  pairs := pairs
  layout := L
  distinct := partnerPortLayout_nodup g hp hc
  digitPositive := partnerPortLayout_digit_positive g hp hc
  digitResolution := partnerPortLayout_digit_resolution g hp hc h
  spacingPositive := h.spacing_pos
  lines := partnerPortLines g hp hc
  layoutLines := fun a _ hl => partnerPortLayout_line_mem g hp hc a hl
  topInLines := partnerPortLayout_top_mem g hp hc
  highest := fun _ hl => partnerPortLayout_highest g hp hc hl
  bands := fun _ hl => partnerPortLayout_bands g hp hc d h hl
  separated := fun _ hl _ hk hlk => partnerPortLayout_separated g hp hc d h hl hk hlk
  angle := angle
  angleSupport := hangle
  usedNonempty := physicalPartnerWords_nonempty g hp hc D angle hgram
  usedLines := fun _ hv _ hi => partnerEncodedWord_occupied_lines g hp hc D angle hangle hv hi
  price := fun _ hv => (partnerPortLayout_occupied_price g hp hc D angle hangle hv).trans hprice
  packet := P
  carries := hcarry
  slots := fun _ _ hnm => partnerFramePacket_slots x H d h.spacing_pos g hp hc angle hangle hnm
  expansion := fun n j _ hf => partnerFramePacket_expansion x H d h.spacing_pos g hp hc angle hangle n j hf
  support := partnerFramePacket_support x H d h.spacing_pos g hp hc angle hangle
  transmission := physicalPartnerTransmission F g hp hc D angle hgram
  minimum := physicalPartnerTransmission_minimum F g hp hc D angle hgram
  transmissionBounds := fun m hm => by
    obtain ⟨v,hv,hv'⟩ := (physicalPartnerTransmission_minimum F g hp hc D angle hgram m).1
    rw [← hv']
    exact physicalPartnerWord_transmission F g hp hc h D angle hangle hm hv


open private anchor from QG.Scalar.BlackHoles.Microscopic.Partners.PartnerPortLayout

private theorem partnerLayout_angular_ne : (L).angularLines 0 ≠ (L).angularLines 1 := by
  have hband := g.band_pos
  simp [partnerPortLayout]
  unfold anchor
  omega

private theorem partnerLayout_line_pos (a : PartnerFrame.Signs) (l : ℕ) (hl : l ∈ (L).lineList a) :
    0 < l := by
  have hb := g.band_pos
  have hl' := (partnerPortLayout_integer_bounds g hp hc (partnerPortLayout_line_mem g hp hc a hl)).1
  omega

/-- The original Haar frame supplies angular coefficients, normalized
actual packets on all slots, and the common minimum transmission. -/
def physicalPartnerPorts (hμ : uniformFrames μ)
    (hprice : mass s (partnerPortGridPrice g.band pairs) = d.partner) : PartnerPorts.Data x H F d D := by
  let B := partnerRotorBasis_ofUniformFrames H D hμ
  let C := partnerHigherSpinFromHaar B hμ
  let E := B.toFrameCoordinates hμ
  have hL := partnerLayout_angular_ne g hp hc
  let a := partnerAngularFrameColumn C E L hL
  have ha (j : Fin D.n) (v : IdleLaw.Word) (hv : v ∈ (a j).support) : (L).angularWord v :=
    partnerAngularFrameColumn_support C E L hL j hv
  have hgram := partnerAngularFrameColumn_gram C E L hL
  refine physicalPartnerPortsOfCarries x H F d g hp hc h D a ha hgram hprice fun n => ⟨?_, ?_, ?_, ?_⟩
  · exact partnerFramePacket_inner x H d h.spacing_pos g hp hc a ha hgram n
  · exact partnerFramePacket_scalarSign x H d h.spacing_pos g hp hc a ha n
  · exact partnerFramePacket_spatialSign x H d h.spacing_pos g hp hc a ha n
  · exact partnerPacket_boost_of_read x C E L hL (partnerPortLayout_nodup g hp hc)
      (partnerLayout_line_pos g hp hc) d h.spacing_pos n _
      (fun j _ hf => partnerFramePacket_expansion x H d h.spacing_pos g hp hc a ha n j hf)

/-- The installed ports retain the real angular coefficients used by the
stationary contact. -/
theorem physicalPartnerPorts_real (hμ : uniformFrames μ)
    (hprice : mass s (partnerPortGridPrice g.band pairs) = d.partner)
    (j : Fin D.n) (v : IdleLaw.Word) :
    let data := physicalPartnerPorts x H F d g hp hc h D hμ hprice
    conj (data.angle j v) = data.angle j v := by
  let B := partnerRotorBasis_ofUniformFrames H D hμ
  exact partnerAngularFrameColumn_real (partnerHigherSpinFromHaar B hμ)
    (B.toFrameCoordinates hμ) L (partnerLayout_angular_ne g hp hc) j v

/-- Every nonzero installed sector has the complete port assignment for
its sign row, with the same packets used for transmission. -/
theorem physicalPartnerPorts_profile (hμ : uniformFrames μ)
    (hprice : mass s (partnerPortGridPrice g.band pairs) = d.partner)
    (slot : ℤ) (j : D.Index) (m : ℕ) :
    let data := physicalPartnerPorts x H F d g hp hc h D hμ hprice
    ∀ᵐ k ∂volume, ∀ σ, x.F.wave m (data.packet slot j) k σ ≠ 0 →
      (∀ l, σ l = sc) ∧ PartnerCode.Profile d (data.layout.lineList j.2) (fun l => frequency c (k l)) := by
  let B := partnerRotorBasis_ofUniformFrames H D hμ
  let C := partnerHigherSpinFromHaar B hμ
  let E := B.toFrameCoordinates hμ
  let hL := partnerLayout_angular_ne g hp hc
  exact partnerFramePacket_profile x H d h.spacing_pos g hp hc h
    (partnerAngularFrameColumn C E L hL)
    (fun j _ hv => partnerAngularFrameColumn_support C E L hL j hv) slot j m

end QG.Scalar.Microscopic
