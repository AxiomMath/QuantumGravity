import QG.Scalar.BlackHoles.Records.Memory.JoinRestoredBudget
import QG.Scalar.BlackHoles.Records.Memory.JoinCappedPhysicalArrival
import QG.Scalar.BlackHoles.Records.Memory.JoinOldMemoryEntropy

/-! Centered heat and prompt restoration after the full old-count projection. -/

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

set_option maxHeartbeats 1400000 in
/-- A centered heat bound and restored-prompt error on the physical
arrival after full old-count truncation supply the uniform mean premise.
The transfer and admission errors enter as a sum of squares. -/
theorem joinOldMemory_promptSchur_of_receiptCappedPhysicalArrival (V : Run Q r) {q : ℝ} (hq : loadTime R + 2 ≤ q)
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
        (∑ a, ‖S (joinRemovalFrom V U (receiptCappedPhysicalArrivalDigits V (arrival A i R h v)) a -
          (prompt a + center a))‖ ^ 2) ≤ loss)
    (v : Letters.E) :
    joinOldMemoryForm V q (joinRotatedGibbsDigits V U axes (fun j => 4 * m j) (fun _ => 0)) v ≤
      (4 * (Real.sqrt heat + Real.sqrt loss +
        Real.sqrt ((‖S‖ ^ 2 * V.oldReceipt.cap) * (2 * δ ^ 2))) ^ 2) * ‖v‖ ^ 2 := by
  let X := joinGibbsMountedPrice V (joinSpectralBasis V U)
    (joinGibbsPrice (joinGibbsDigitChart V axes) (fun j => 4 * m j) (fun _ => 0))
  let T := V.inverse.read 0 (V.read.d.read (joinOnlyPart Q) X)
  let e := 4 * (Real.sqrt heat + Real.sqrt loss +
    Real.sqrt ((‖S‖ ^ 2 * V.oldReceipt.cap) * (2 * δ ^ 2))) ^ 2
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
      (receiptCappedPhysicalArrivalDigits V (arrival A i R h w)) center prompt hp hcenter hloss
      (admittedOldDigits_receiptCappedPhysicalArrival_le V w hw.le)
  have hvw : (‖v‖ : ℂ) • w = v := by
    rw [Complex.coe_smul, NormedSpace.norm_smul_normalize]
  calc
    _ = ‖v‖ ^ 2 * (⟪w, T w⟫_ℂ).re := by
      conv_lhs => rw [← hvw]
      rw [map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
        ← mul_assoc, ← Complex.ofReal_mul, Complex.re_ofReal_mul, ← pow_two]
    _ ≤ _ := (mul_le_mul_of_nonneg_left hmean (sq_nonneg _)).trans_eq (mul_comm _ _)

set_option maxHeartbeats 1400000 in
/-- The same receipt controls the transport of the capped physical
comparison and the old-count flag in the installed join entropy estimate. -/
theorem joinOnly_entropy_le_of_receiptCappedPhysicalArrival (V : Run Q r) (hc : V.charge ε)
    {ρ : State Letters} {ν : State Q.tape.H} (hν : Reduced V.read.record.pull ρ ν)
    {q : ℝ} (hq : loadTime R + 2 ≤ q) (π : Path Q.timing)
    {ι κ K : Type} [Fintype ι] [Fintype κ] [Fintype K]
    (axes : ι ⊕ κ ≃ ↥(joinOnlyPart Q))
    (U : Unitary (Register ↥(joinOnlyPart Q)) (Register ↥(joinOnlyPart Q)))
    (P : Submodule ℂ (Register ↥(joinOnlyPart Q)).E)
    (W W_inv : Op (Register ↥(joinOnlyPart Q))) (hW : 1 ≤ W)
    (hInv : ∀ v, W_inv ((CFC.sqrt W).adjoint (CFC.sqrt W v)) = v)
    (basis : OrthonormalBasis K ℂ (Register ↥(joinOnlyPart Q)).E)
    (w : K → ℝ) (hw : ∀ j, 1 ≤ w j)
    (hSpectral : ∀ j, W_inv (basis j) = ((w j)⁻¹ : ℂ) • basis j)
    (m : ι → ℝ)
    (hHeat : ∀ j, U (ket (axes (Sum.inl j))) ∈ Pᗮ)
    (hEig : ∀ j, promptSchurPrice P (CFC.sqrt W) (U (ket (axes (Sum.inl j)))) =
      (m j : ℂ) • U (ket (axes (Sum.inl j))))
    (hPrompt : ∀ j, U (ket (axes (Sum.inr j))) ∈ P)
    {β weight heat loss : ℝ} (hβ : 1 ≤ β) (hweight : 0 ≤ weight)
    (hmax : ∀ j, |4 * m j| ≤ weight)
    (harrival : ∀ v : Letters.E, ‖v‖ = 1 →
      ∃ center prompt : JoinOldRemovalIndex V → (Register ↥(joinOnlyPart Q)).E,
        (∀ a, prompt a ∈ P) ∧ (∑ a, ‖CFC.sqrt W (center a)‖ ^ 2) ≤ heat ∧
        (∑ a, ‖CFC.sqrt W (joinRemovalFrom V U (receiptCappedPhysicalArrivalDigits V (arrival A i R h v)) a -
          (prompt a + center a))‖ ^ 2) ≤ loss) :
    let mean := 4 * (Real.sqrt heat + Real.sqrt loss +
      Real.sqrt ((‖CFC.sqrt W‖ ^ 2 * V.oldReceipt.cap) * (2 * δ ^ 2))) ^ 2
    let quote := joinCountOverflowQuote (centralFinalCutLabels V (joinOnlyPart Q)).card
    let e := R ^ (-15/8 + ε)
    let paid := mean + (weight * (V.oldReceipt.cap : ℝ) + 1) * e +
      quote * (δ ^ 2 + e)
    ∃ t, V.read.d.size ν (joinOnlyPart Q) t ∧ t / R ^ 2 ≤
      (β * paid + (2 * Real.exp (1 - β) * (∑ j, Real.exp (-w j)) +
        (Module.finrank ℂ P : ℝ) * Real.log ((V.oldReceipt.cap : ℝ) + 1) + Real.log 2)) / R ^ 2 := by
  intro mean quote e paid
  have hmean := joinOldMemory_promptSchur_of_receiptCappedPhysicalArrival V hq π U axes P
    (CFC.sqrt W) m hEig hPrompt harrival
  have htail := centeredFullOldCountExcess_le_of_receipt V π ρ
  exact joinOnly_entropy_le_promptSchurOldMemory V hc hν hq π axes U P W W_inv hW
    hInv basis w hw hSpectral m hHeat hEig hPrompt hβ hweight hmax hmean htail le_rfl

end QG.Scalar.Records
