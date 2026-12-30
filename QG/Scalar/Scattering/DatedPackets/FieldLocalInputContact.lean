import QG.Scalar.Scattering.DatedPackets.FieldLocalInput
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickOccupationUncut
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexPlateauBand

/-! Local input translations in the pointwise cube contact pairing. -/

noncomputable section

open scoped InnerProductSpace

namespace QG.Scalar.Scattering

open ScalarModel Boson Fields

open private countSpatial from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountSpatial
open private countMiddleTranslate from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountPhysicalContact
open private wickSpatial_cancel from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickOccupationUncut

/-- The integrand of `wickVertexCubeTranslatedForm` at `b` uses zero-translation
outer annihilators and the unshifted middle block after translating both inputs. -/
theorem fieldLocalInput_cube_integrand {N : ℕ} (C : WickVertexCubeFamily N)
    (l : Fin 3 → WickVertexCubeLabel N) {H : Hilbert} (S : Sectors H)
    {ħ : ℝ} (hħ : ħ ≠ 0) (m cap : ℕ) (F : ℕ → ℝ) (u v : H.E) (b : Space3) :
    ⟪relativeEntry_countAnnihilation S (m+1)
        (relativeEntry_countProbe_memLp (C.amplitude (l 0)) b) u,
      countMiddleTranslate S ħ (relativeEntry_countMiddle (wickVertexCubeColumns C l S) cap
        (wickVertexCubeSlot l 1) F) b
        (relativeEntry_countAnnihilation S m (relativeEntry_countProbe_memLp (C.amplitude (l 2)) b) v)⟫_ℂ =
    ⟪relativeEntry_countAnnihilation S (m+1)
        (relativeEntry_countProbe_memLp (C.amplitude (l 0)) 0) (fieldLocalInput S ħ b u),
      relativeEntry_countMiddle (wickVertexCubeColumns C l S) cap (wickVertexCubeSlot l 1) F
        (relativeEntry_countAnnihilation S m
          (relativeEntry_countProbe_memLp (C.amplitude (l 2)) 0) (fieldLocalInput S ħ b v))⟫_ℂ := by
  rw [relativeEntry_countAnnihilation_spatial S hħ (m+1) (C.amplitude (l 0)) u b,
    relativeEntry_countAnnihilation_spatial S hħ m (C.amplitude (l 2)) v b]
  have hCancel (w : H.E) : countSpatial S ħ (-b) (countSpatial S ħ b w) = w := by
    simpa only [neg_neg] using wickSpatial_cancel S ħ (-b) w
  simp only [countMiddleTranslate, ContinuousLinearMap.comp_apply, unitaryOp,
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry, hCancel]
  exact (countSpatial S ħ b).inner_map_map _ _

end QG.Scalar.Scattering
