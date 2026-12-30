import QG.Scalar.BlackHoles.Records.Memory.JoinOldHeatMajorization
import QG.Scalar.BlackHoles.Records.Memory.JoinRemovalTransport
import QG.Scalar.BlackHoles.Records.Memory.JoinPhysicalArrivalDigits
import QG.Scalar.BlackHoles.Records.Memory.JoinPromptArrayBudget

/-! Transport the restored physical arrival into the installed join's ordinary mean. -/

noncomputable section
open scoped Classical InnerProductSpace ComplexConjugate

namespace QG.Scalar.Records

open ScalarModel ScalarModel.BH ScalarModel.BH.Driven ScalarModel.RecordTape Witness Recognition
open Canonical.BH.Driven Canonical.BodyLaunch

variable {c : Constants} {x : Realized c} {field : ScalarModel.Field x} {J : ℝ}
variable {F : Barrier} {f : Factors x} {B : Canonical.BH.System field f J F}
variable {i : Bool} {b : Radius} {d : Mesh} {p : Body.Calibration b}
variable {M : Body.Assignment f p} {A : Canonical.BH.Occupation B}
variable {R : ℝ} {h : R ≥ A.first} {ε C δ : ℝ} {Q : Plan M A i h d ε C δ}
variable {r : Q.Settings}

private abbrev Modes := ↥(joinOnlyPart Q)

set_option maxHeartbeats 1300000 in
/-- A comparison on the full old digits can supply the centered heat and
restored prompt on the literal admitted join. Three separately bounded
errors enter through their Hilbert norms on the same finite index set. -/
theorem joinOldMemory_promptSchur_of_restored (V : Run Q r) {q : ℝ} (hq : loadTime R + 2 ≤ q)
    (π : Path Q.timing) (U : Unitary (Register (Modes (Q := Q))) (Register (Modes (Q := Q))))
    {ι κ : Type} [Fintype ι] [Fintype κ] (axes : ι ⊕ κ ≃ Modes (Q := Q))
    (P : Submodule ℂ (Register (Modes (Q := Q))).E) (S : Op (Register (Modes (Q := Q)))) (m : ι → ℝ)
    (heig : ∀ j, promptSchurPrice P S (U (ket (axes (Sum.inl j)))) =
      (m j : ℂ) • U (ket (axes (Sum.inl j))))
    (hprompt : ∀ j, U (ket (axes (Sum.inr j))) ∈ P) (v : Letters.E)
    (comparison : Fin (D d R Q.start) → (OldRegister Q.radiation).E)
    (center prompt : JoinOldRemovalIndex V → (Register (Modes (Q := Q))).E)
    (hp : ∀ a, prompt a ∈ P)
    {heat loss discrepancy : ℝ}
    (hcenter : (∑ a, ‖S (center a)‖ ^ 2) ≤ heat)
    (hloss : (∑ a, ‖S (joinRemovalFrom V U comparison a - (prompt a + center a))‖ ^ 2) ≤ loss)
    (hcomparison : (∑ j, ‖admittedOldDigitVector V v j - comparison j‖ ^ 2) ≤ discrepancy) :
    joinOldMemoryForm V q (joinRotatedGibbsDigits V U axes (fun j => 4 * m j) (fun _ => 0)) v ≤
      4 * (Real.sqrt heat + Real.sqrt loss +
        Real.sqrt ((‖S‖ ^ 2 * V.oldReceipt.cap) * discrepancy)) ^ 2 := by
  let actual := joinOldRemovalColumn V U v
  let restored := joinRemovalFrom V U comparison
  let lossColumn := fun a => restored a - (prompt a + center a)
  let digitError := fun a => actual a - restored a
  have hchart (a : JoinOldRemovalIndex V) :
      actual a = prompt a + center a + lossColumn a + digitError a := by
    dsimp only [lossColumn, digitError]
    abel
  have herror : (∑ a, ‖S (digitError a)‖ ^ 2) ≤
      (‖S‖ ^ 2 * V.oldReceipt.cap) * discrepancy :=
    (joinOldRemoval_weighted_difference_le V U S v comparison).trans
      (mul_le_mul_of_nonneg_left hcomparison (by positivity))
  rw [joinOldMemory_promptSchur_eq V hq π U axes P S m heig hprompt v]
  exact mul_le_mul_of_nonneg_left
    (promptSchur_residual_array_le P S actual center prompt lossColumn digitError hp hchart hcenter hloss herror)
    (by norm_num)

set_option maxHeartbeats 1400000 in
/-- A centered heat bound (including any phase population) and a restored
prompt error on the physical arrival supply the uniform mean premise of
the entropy receiver. Admission contributes only its original tolerance. -/
theorem joinOldMemory_promptSchur_of_physicalArrival (V : Run Q r) {q : ℝ} (hq : loadTime R + 2 ≤ q)
    (π : Path Q.timing) (U : Unitary (Register (Modes (Q := Q))) (Register (Modes (Q := Q))))
    {ι κ : Type} [Fintype ι] [Fintype κ] (axes : ι ⊕ κ ≃ Modes (Q := Q))
    (P : Submodule ℂ (Register (Modes (Q := Q))).E) (S : Op (Register (Modes (Q := Q)))) (m : ι → ℝ)
    (heig : ∀ j, promptSchurPrice P S (U (ket (axes (Sum.inl j)))) =
      (m j : ℂ) • U (ket (axes (Sum.inl j))))
    (hprompt : ∀ j, U (ket (axes (Sum.inr j))) ∈ P)
    {heat loss : ℝ}
    (harrival : ∀ v : Letters.E, ‖v‖ = 1 →
      ∃ center prompt : JoinOldRemovalIndex V → (Register (Modes (Q := Q))).E,
        (∀ a, prompt a ∈ P) ∧ (∑ a, ‖S (center a)‖ ^ 2) ≤ heat ∧
        (∑ a, ‖S (joinRemovalFrom V U (physicalArrivalOldDigits V (arrival A i R h v)) a -
          (prompt a + center a))‖ ^ 2) ≤ loss)
    (v : Letters.E) :
    joinOldMemoryForm V q (joinRotatedGibbsDigits V U axes (fun j => 4 * m j) (fun _ => 0)) v ≤
      (4 * (Real.sqrt heat + Real.sqrt loss +
        Real.sqrt ((‖S‖ ^ 2 * V.oldReceipt.cap) * δ ^ 2)) ^ 2) * ‖v‖ ^ 2 := by
  let X := joinGibbsMountedPrice V (joinSpectralBasis V U)
    (joinGibbsPrice (joinGibbsDigitChart V axes) (fun j => 4 * m j) (fun _ => 0))
  let T := V.inverse.read 0 (V.read.d.read (joinOnlyPart Q) X)
  let e := 4 * (Real.sqrt heat + Real.sqrt loss +
    Real.sqrt ((‖S‖ ^ 2 * V.oldReceipt.cap) * δ ^ 2)) ^ 2
  have hform (w : Letters.E) :
      (⟪w, T w⟫_ℂ).re =
        joinOldMemoryForm V q (joinRotatedGibbsDigits V U axes (fun j => 4 * m j) (fun _ => 0)) w :=
    centeredJoin_rotatedGibbs_eq_oldMemory V hq U axes (fun j => 4 * m j) (fun _ => 0) π w
  change _ ≤ e * ‖v‖ ^ 2
  rw [← hform]
  by_cases hv : v = 0
  · simp [hv]
  let w := NormedSpace.normalize v
  have hw : ‖w‖ = 1 := NormedSpace.norm_normalize hv
  obtain ⟨center, prompt, hp, hcenter, hloss⟩ := harrival w hw
  have hmean : (⟪w, T w⟫_ℂ).re ≤ e := by
    rw [hform]
    exact joinOldMemory_promptSchur_of_restored V hq π U axes P S m heig hprompt w
      (physicalArrivalOldDigits V (arrival A i R h w)) center prompt hp hcenter hloss
      (admittedOldDigits_physicalArrival_le V w hw.le)
  have hvw : (‖v‖ : ℂ) • w = v := by
    rw [Complex.coe_smul, NormedSpace.norm_smul_normalize]
  calc
    _ = ‖v‖ ^ 2 * (⟪w, T w⟫_ℂ).re := by
      conv_lhs => rw [← hvw]
      rw [map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
        ← mul_assoc, ← Complex.ofReal_mul, Complex.re_ofReal_mul, ← pow_two]
    _ ≤ _ := (mul_le_mul_of_nonneg_left hmean (sq_nonneg _)).trans_eq (mul_comm _ _)

end QG.Scalar.Records
