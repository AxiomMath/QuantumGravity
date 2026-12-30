import QG.Scalar.Measurements.Stations.Recovery.StationCheckedFlag
import QG.Scalar.Measurements.Stations.Recovery.StationCheckedProduct

/-! The whole outer correction on one split, including the failure flag,
the marginal, and all observations on the retained residual. -/

noncomputable section

open scoped Classical InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Shares QG.Canonical.StationRows QG.Witness QG.Recognition QG.Scalar.Records

set_option autoImplicit false

variable {N : ℕ} {k : Scale N} {C₅ : Encoder} (E : Code k C₅)
  {B residual input : Hilbert} (pre : Split (Logical k) residual input) (read : Iso B input)

/-- Complete the given pre-decoding split and reader with the exact
outer correction on every common set of at most `k.s/80` bands. -/
def stationChecked : Checked E B := by
  let out := hasSplit (Corrected E) residual
  let post : Split (Corrected E) residual out.choose := Classical.choice out.choose_spec
  let action := station_product_isometry pre post (correctionOuter E)
  let waste := hasSplit (Syndrome E) residual
  let keep : Split (Syndrome E) residual waste.choose := Classical.choice waste.choose_spec
  let regroup := station_regroup (correctionCode E) post keep
  exact {
    residual := residual
    input := input
    pre := pre
    read := read
    inner := postChannel (inclusionChannel read) pre.left
    marginal := fun X => station_inclusion_pull read (pre.left.pull X)
    syndrome := Syndrome E
    corrected := Corrected E
    code := correctionCode E
    outer := correctionOuter E
    corrects := fun e he => ⟨ket (Sum.inl ⟨e,he⟩), correctionOuter_good E ⟨e,he⟩⟩
    project := correctionProject E
    selfAdjoint := (correctionProject_projection E).isSelfAdjoint
    idempotent := (correctionProject_projection E).isIdempotentElem.eq
    range := correctionProject_range E
    flag := correctionFlag E
    flagProjection := ⟨(correctionFlag_projection E).isSelfAdjoint,
      (correctionFlag_projection E).isIdempotentElem.eq⟩
    tested := correctionFlag_tested E
    replacement := correctionReplacement E
    output := out.choose
    post := post
    correction := action.choose
    acts := action.choose_spec
    waste := waste.choose
    retained := keep
    split := regroup.choose
    regroup := regroup.choose_spec
  }

theorem stationChecked_inputs :
    (stationChecked E pre read).residual = residual ∧ (stationChecked E pre read).input = input ∧
      HEq (stationChecked E pre read).pre pre ∧ HEq (stationChecked E pre read).read read :=
  ⟨rfl,rfl,HEq.rfl,HEq.rfl⟩

end QG.Scalar.Measurements.Stations
