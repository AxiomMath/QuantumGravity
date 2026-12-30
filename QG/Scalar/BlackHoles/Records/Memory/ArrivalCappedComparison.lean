import QG.Scalar.BlackHoles.Records.Memory.JoinCappedPhysicalBudget
import QG.Scalar.BlackHoles.Records.Memory.JoinPromptArrayBudget

/-! Literal capped arrival tests and transfer of separately controlled
physical and phase chart errors into the installed removal coordinates. -/

noncomputable section
open scoped Classical InnerProductSpace ComplexConjugate

namespace QG.Scalar.Records

open ScalarModel ScalarModel.BH ScalarModel.BH.Driven ScalarModel.RecordTape Witness Recognition
open Canonical.BH.Driven Canonical.BodyLaunch
open private insertJoinDigits from QG.Scalar.BlackHoles.Records.Memory.JoinOldMemorySections
open private arrayNorm_le_sqrt arrayNorm_sq from QG.Scalar.BlackHoles.Records.Memory.JoinPromptArrayBudget

variable {c : Constants} {x : Realized c} {field : ScalarModel.Field x} {J : ℝ}
variable {F : Barrier} {f : Factors x} {B : Canonical.BH.System field f J F}
variable {i : Bool} {b : Radius} {d : Mesh} {p : Body.Calibration b}
variable {M : Body.Assignment f p} {A : Canonical.BH.Occupation B}
variable {R : ℝ} {h : R ≥ A.first} {ε C δ : ℝ} {Q : Plan M A i h d ε C δ}
variable {r : Q.Settings}

private abbrev Modes := ↥(joinOnlyPart Q)

/-- The actual lifted removal test, with the receipt's complete old-digit
cap applied inside the physical lift. -/
def receiptCappedRemovedModeTest (V : Run Q r)
    (U : Unitary (Register (Modes (Q := Q))) (Register (Modes (Q := Q))))
    (a : JoinOldRemovalIndex V) (j : Modes (Q := Q)) : x.H.E :=
  let n := (cappedNumberDegreeEquiv V.oldReceipt.cap).symm ⟨a.2.2.1.succ, restoreOne a.2.2.2 j⟩
  let z := joinSpectralBasis V U ((joinNumberEquiv V).symm (Sum.inl n))
  physicalArrivalBodyTest V a.1 (receiptOldDigitCap V (labelIso (insertJoinDigits Q a.2.1)
    (labelInclusion (centralFinalCutLabels V (joinOnlyPart Q)) z)))

set_option maxHeartbeats 1500000 in
/-- The Weyl is moved to the adjoint of the complete lifted test.
The mate branch conjugates the scalar coefficient and reflects the test
before applying the same Weyl adjoint. -/
theorem receiptCappedRemovedMode_displaced_pair (V : Run Q r)
    (U : Unitary (Register (Modes (Q := Q))) (Register (Modes (Q := Q))))
    (a : JoinOldRemovalIndex V) (j : Modes (Q := Q)) (W : Op x.H) (v : x.H.E) :
    let test := receiptCappedRemovedModeTest V U a j
    let coeff (w : x.H.E) :=
      (U.symm (joinRemovalFrom V U (receiptCappedPhysicalArrivalDigits V w) a)).ofLp j
    let weight : ℂ := (Real.sqrt ((a.2.2.2.val j : ℝ) + 1) : ℂ)
    let mate := x.θ.boundary.symmetry.mate
    coeff (W v) = weight * ⟪W.adjoint test, v⟫_ℂ ∧
      coeff (mate (W v)) = weight * conj ⟪W.adjoint (mate test), v⟫_ℂ := by
  intro test coeff weight mate
  have hl (w : x.H.E) : coeff w = weight * ⟪test, w⟫_ℂ :=
    joinRemovalFrom_receiptCappedPhysicalArrival_entry V U w a j
  constructor
  · rw [hl, ContinuousLinearMap.adjoint_inner_left]
  · have ha := x.θ.boundary.symmetry.anti (mate test) (W v)
    change ⟪mate (mate test), mate (W v)⟫_ℂ = conj ⟪mate test, W v⟫_ℂ at ha
    have hi : mate (mate test) = test := x.θ.boundary.symmetry.involutive test
    rw [hi] at ha
    rw [hl, ha, ContinuousLinearMap.adjoint_inner_left]

/-- Reassemble the installed removal array from coefficients of the
actual lifted tests. The square-root occupation belongs to the test readout. -/
def receiptCappedRemovalFromTests (V : Run Q r)
    (U : Unitary (Register (Modes (Q := Q))) (Register (Modes (Q := Q))))
    (coeff : JoinOldRemovalIndex V → Modes (Q := Q) → ℂ)
    (a : JoinOldRemovalIndex V) : (Register (Modes (Q := Q))).E :=
  U (WithLp.toLp 2 (fun j => (Real.sqrt ((a.2.2.2.val j : ℝ) + 1) : ℂ) * coeff a j))

set_option maxHeartbeats 1200000 in
theorem receiptCappedRemovalFromTests_eq (V : Run Q r)
    (U : Unitary (Register (Modes (Q := Q))) (Register (Modes (Q := Q))))
    (v : x.H.E) :
    receiptCappedRemovalFromTests V U (fun a j => ⟪receiptCappedRemovedModeTest V U a j, v⟫_ℂ) =
      joinRemovalFrom V U (receiptCappedPhysicalArrivalDigits V v) := by
  funext a
  apply U.symm.injective
  rw [receiptCappedRemovalFromTests, U.symm_apply_apply]
  apply PiLp.ext
  intro j
  exact (joinRemovalFrom_receiptCappedPhysicalArrival_entry V U v a j).symm

set_option maxHeartbeats 1600000 in
/-- A comparison of the exact lifted coefficients pays its own chart
error and the capped physical approximation error in separate norms. -/
theorem receiptCappedRemoval_chart_error (V : Run Q r)
    (U : Unitary (Register (Modes (Q := Q))) (Register (Modes (Q := Q))))
    (S : Op (Register (Modes (Q := Q)))) (v : Letters.E) (comparison : x.H.E)
    (target : JoinOldRemovalIndex V → (Register (Modes (Q := Q))).E)
    {physicalError chartError : ℝ}
    (hphysical : ‖arrival A i R h v - comparison‖ ^ 2 ≤ physicalError)
    (hchart : (∑ a, ‖S (joinRemovalFrom V U (receiptCappedPhysicalArrivalDigits V comparison) a -
      target a)‖ ^ 2) ≤ chartError) :
    (∑ a, ‖S (joinRemovalFrom V U (receiptCappedPhysicalArrivalDigits V (arrival A i R h v)) a -
      target a)‖ ^ 2) ≤
      (Real.sqrt ((‖S‖ ^ 2 * V.oldReceipt.cap) * physicalError) + Real.sqrt chartError) ^ 2 := by
  let actual := joinRemovalFrom V U (receiptCappedPhysicalArrivalDigits V (arrival A i R h v))
  let model := joinRemovalFrom V U (receiptCappedPhysicalArrivalDigits V comparison)
  let err₁ : JoinOldRemovalIndex V → (Register (Modes (Q := Q))).E :=
    fun a => S (actual a - model a)
  let err₂ : JoinOldRemovalIndex V → (Register (Modes (Q := Q))).E :=
    fun a => S (model a - target a)
  let totalError : JoinOldRemovalIndex V → (Register (Modes (Q := Q))).E :=
    fun a => S (actual a - target a)
  have h₁ : (∑ a, ‖err₁ a‖ ^ 2) ≤ (‖S‖ ^ 2 * V.oldReceipt.cap) * physicalError :=
    (joinRemovalFrom_receiptCappedPhysicalArrival_difference_le V U S _ _).trans
      (mul_le_mul_of_nonneg_left hphysical (by positivity))
  have h₂ : (∑ a, ‖err₂ a‖ ^ 2) ≤ chartError := hchart
  have he : WithLp.toLp 2 totalError = WithLp.toLp 2 err₁ + WithLp.toLp 2 err₂ := by
    apply PiLp.ext
    intro a
    change S (actual a - target a) = S (actual a - model a) + S (model a - target a)
    rw [← map_add, sub_add_sub_cancel]
  change (∑ a, ‖totalError a‖ ^ 2) ≤ _
  rw [← arrayNorm_sq, he]
  exact pow_le_pow_left₀ (norm_nonneg _)
    ((norm_add_le _ _).trans (add_le_add (arrayNorm_le_sqrt err₁ h₁) (arrayNorm_le_sqrt err₂ h₂))) 2

end QG.Scalar.Records
