import QG.Scalar.BlackHoles.Records.Outgoing.InstalledBodyPulseIntegral

/-! The original body and receipt charts agree at the same date. The
ordinary propagator pays the intervening wait before the receipt starts. -/

noncomputable section

open Set MeasureTheory
open scoped Interval

namespace QG.Scalar.Records

open ScalarModel ScalarModel.Null ScalarModel.BH ScalarModel.BH.Driven
open QG.Canonical.BH.Driven QG.Canonical.BodyLaunch
open private bodyPulseEndpoints from QG.Scalar.BlackHoles.Records.Outgoing.InstalledBodyPulseIntegral

variable {c : Constants} {x : Realized c} {w : ScalarModel.Field x} {j : ℝ}
variable {F : Barrier} {f : Factors x} {B : QG.Canonical.BH.System w f j F}
variable {i : Bool} {R : ℝ} {b : Radius} {d : Mesh} {p : Body.Calibration b}
variable {M : Body.Assignment f p} {A : QG.Canonical.BH.Occupation B} {h : R ≥ A.first}
variable {ε C δ : ℝ} {Q : Plan M A i h d ε C δ} {r : Q.Settings}

theorem installedBody_last_le_receipt_first (V : Run Q r) (hR : 1 ≤ R) :
    V.commands.move.last ≤ V.commands.guides.first := by
  rw [V.commands.row.last]
  exact (add_le_add_right (Real.rpow_le_one_of_one_le_of_nonpos hR (by norm_num : (-7 / 8 : ℝ) ≤ 0)) _
    ).trans V.commands.begin.1

/-- The body endpoint is the original before column of the receiver,
evaluated at the body's own endpoint and with its full scalar phase. -/
theorem installedBody_last_eq_receipt_before (V : Run Q r) (ρ : ℝ) (v : Letters.E) :
    let a := V.commands.move.last
    bodyPulseComparison V ρ v (a - ρ) =
      ((-Complex.I) * bodyPulseCarrier V ρ (a - ρ)) •
        V.oldReceipt.before a ρ (Q.load.ψ v) := by
  dsimp only
  rw [(bodyPulseEndpoints V ρ v).2, bodyPulseOutgoing, sub_add_cancel,
    bodyLeaving_eq_oldReceiptBefore, smul_smul]

/-- At the receipt seam the continued outgoing column is exactly the
first column of the old-receipt orbit, at the original common phase. -/
theorem installedBody_outgoing_eq_receipt_first (V : Run Q r) (ρ : ℝ) (v : Letters.E) :
    let b := V.commands.guides.first
    (-Complex.I) • bodyPulseOutgoing V ρ v (b - ρ) =
      ((-Complex.I) * bodyPulseCarrier V ρ (b - ρ)) •
        oldReceiptOrbit V ρ (Q.load.ψ v) b := by
  dsimp only
  rw [bodyPulseOutgoing, sub_add_cancel, bodyLeaving_eq_oldReceiptBefore,
    oldReceiptOrbit_first, smul_smul]

/-- The actual wait from the short drive to the old receipt. The installed
schedule is charged on the freely continued outgoing column. The final
free-column defect is evaluated against the phased before-receipt state
at the receipt's own first date. -/
theorem installedBody_to_receipt_ordinary_bound (V : Run Q r) (hR : 1 ≤ R)
    (ρ : ℝ) (v : Letters.E) (vin : Q.base.kit.H.E) (Bbody : ℝ)
    (hb : ‖prepinOrdinary V.engine V.commands.move.first V.commands.move.last vin -
      (-Complex.I) • bodyPulseOutgoing V ρ v (V.commands.move.last - ρ)‖ ≤ Bbody) :
    let a := V.commands.move.last
    let b := V.commands.guides.first
    let ψ := (-Complex.I) • bodyPulseOutgoing V ρ v (a - ρ)
    let χ := ((-Complex.I) * bodyPulseCarrier V ρ (b - ρ)) •
      oldReceiptOrbit V ρ (Q.load.ψ v) b
    ‖prepinOrdinary V.engine V.commands.move.first b vin - χ‖ ≤
      Bbody + (∫ s in a..b, ‖V.engine.schedule s (Q.base.kit.free (c.length * (s - a)) ψ)‖) +
        ‖Q.base.kit.free (c.length * (b - a)) ψ - χ‖ := by
  intro a b ψ χ
  let U := prepinOrdinary V.engine a b
  let v' := prepinOrdinary V.engine V.commands.move.first a vin
  have he : prepinOrdinary V.engine V.commands.move.first b vin = U v' :=
    (prepinOrdinary_compose V.engine V.commands.move.first a b vin).symm
  rw [he]
  calc
    ‖U v' - χ‖ ≤ ‖U v' - U ψ‖ + ‖U ψ - χ‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ Bbody + (‖U ψ - Q.base.kit.free (c.length * (b - a)) ψ‖ +
        ‖Q.base.kit.free (c.length * (b - a)) ψ - χ‖) := by
      rw [← map_sub, LinearIsometryEquiv.norm_map]
      exact add_le_add hb (norm_sub_le_norm_sub_add_norm_sub _ _ _)
    _ ≤ _ := by
      rw [add_assoc]
      exact add_le_add le_rfl (add_le_add
        (prepinOrdinary_compare_free V.engine (installedBody_last_le_receipt_first V hR) ψ) le_rfl)

end QG.Scalar.Records
