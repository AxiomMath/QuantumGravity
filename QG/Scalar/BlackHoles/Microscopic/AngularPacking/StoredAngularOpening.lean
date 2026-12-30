import QG.Scalar.BlackHoles.Microscopic.AngularPacking.StoredAngularCut
import QG.Scalar.BlackHoles.Microscopic.AngularPacking.StoredAngularFock

/-! The common-frame scalar partner on the original opening and stored price. -/

noncomputable section

open MeasureTheory QG.ScalarModel QG.ScalarModel.BH QG.Canonical QG.Scalar.Binding
open scoped ContDiff

namespace QG.Scalar.Microscopic.StoredAngularOpening

open StoredPartnerColumns (count)
open StoredAngularProfiles

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
  {s : IdleLaw.Setting} {μ : Measure Mat3} {m τ C : ℝ}

/-- The original six- and seven-scalar cuts carry the full canonical partner
frame at each positive mass with the stated band room. In each scalar sector
the same price envelope is used for all proper and reflected characters. -/
theorem opening (P : QG.Canonical.BH.IdleLaw.Opening B s) (D : PartnerFrame.Data s μ)
    (hμ : uniformFrames μ) (hm : 0 < m) (hports : 7 * P.ports.C < C) (hdesign : P.d.C < C) :
    ∃ (W : Bool → Fin 3 → ℝ → ℝ)
      (U : ∀ odd, PriceEnvelope c s P.d.partner m τ C (W odd) odd),
      (∀ odd j, ContDiff ℝ ∞ (W odd j)) ∧
      ∃ v : D.Index → x.H.E, PartnerFrame.Carries D x v ∧
        ∀ j, BodyPlacement.Partner x s P.d.partner m τ C (v j) ∧
          x.F.wave (count j.2.2) (v j) =ᵐ[volume]
            vacancyScalarSector (wave D (U j.2.2) (j.1,j.2.1)) := by
  classical
  have hC : 0 < C := (mul_pos (by norm_num) (zero_lt_one.trans P.ports.large)).trans hports
  have he : 0 < P.d.partner := P.d.allowed.2.2.2.2.2.2.2.2.1
  have hroom := StoredPartnerBands.room_of_original_price P hports hdesign
  choose W hW hU using fun odd =>
    StoredAngularCut.exists_envelope (c := c) (τ := τ) hroom he hm hC odd
  let U (odd : Bool) := (hU odd).some
  exact ⟨W, U, hW, StoredAngularFock.install x D U hW hμ⟩

end QG.Scalar.Microscopic.StoredAngularOpening
