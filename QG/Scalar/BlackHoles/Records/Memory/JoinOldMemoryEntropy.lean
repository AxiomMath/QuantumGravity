import QG.Scalar.BlackHoles.Records.Memory.JoinInstalledRotatedMean
import QG.Scalar.BlackHoles.Records.Memory.JoinRotatedPriceNorm

/-! Entropy on the actual join cut from its physical old-memory price. -/

noncomputable section
open scoped Classical InnerProductSpace

namespace QG.Scalar.Records

open ScalarModel ScalarModel.BH ScalarModel.BH.Driven ScalarModel.RecordTape Witness Recognition
open Canonical.BH.Driven Canonical.BodyLaunch

variable {c : Constants} {x : Realized c} {field : ScalarModel.Field x} {J : ℝ}
variable {F : Barrier} {f : Factors x} {B : Canonical.BH.System field f J F}
variable {i : Bool} {b : Radius} {d : Mesh} {p : Body.Calibration b}
variable {M : Body.Assignment f p} {A : Canonical.BH.Occupation B}
variable {R : ℝ} {h : R ≥ A.first} {ε C δ : ℝ} {Q : Plan M A i h d ε C δ}
variable {r : Q.Settings}

set_option maxHeartbeats 1400000 in
/-- The join entropy of the actual charged state is paid by the ordinary
old-memory form, the comparison error and the measured full-old count tail.
Every charged count-excess label is included in the partition. -/
theorem joinOnly_entropy_le_promptSchurOldMemory (V : Run Q r) (hc : V.charge ε)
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
    {β weight mean tail joinError : ℝ} (hβ : 1 ≤ β) (hweight : 0 ≤ weight)
    (hmax : ∀ j, |4 * m j| ≤ weight)
    (hmean : ∀ v, joinOldMemoryForm V q (joinRotatedGibbsDigits V U axes
        (fun j => 4 * m j) (fun _ => 0)) v ≤ mean * ‖v‖ ^ 2)
    (htail : (ρ.read (V.inverse.read 0 (1 - occupiedEffect V.occupiedRead.coords Q.radiation.old
      (occupations Q.radiation.old V.oldReceipt.cap)))).re ≤ tail)
    (hbudget :
      let quote := joinCountOverflowQuote (centralFinalCutLabels V (joinOnlyPart Q)).card
      let e := R ^ (-15/8 + ε)
      let paid := mean + (weight * (V.oldReceipt.cap : ℝ) + 1) * e + quote * (tail + e)
      (β * paid + (2 * Real.exp (1 - β) * (∑ j, Real.exp (-w j)) +
        (Module.finrank ℂ P : ℝ) * Real.log ((V.oldReceipt.cap : ℝ) + 1) + Real.log 2)) / R ^ 2 ≤
        joinError) :
    ∃ t, V.read.d.size ν (joinOnlyPart Q) t ∧ t / R ^ 2 ≤ joinError := by
  let n := (centralFinalCutLabels V (joinOnlyPart Q)).card
  let qflag := joinCountOverflowQuote n
  have hcard : Fintype.card ↥(joinCountOverflowLabels V) ≤ n := by
    rw [Fintype.card_coe]
    exact Finset.card_le_card (Finset.filter_subset _ _)
  have hZ := joinCountOverflow_partition_le hcard hβ
  have hZlog : Real.log (1 + ∑ _ : ↥(joinCountOverflowLabels V), Real.exp (-(β * qflag))) ≤
      Real.log 2 := Real.log_le_log
        (by positivity) (by linarith only [hZ])
  have hnorm := joinRotatedOrdinaryPrice_norm_le V U axes (fun j => 4 * m j) hweight hmax
  have hpos : 0 < weight * (V.oldReceipt.cap : ℝ) + 1 := by positivity
  have hmean' := installedJoin_rotatedGibbs_mean_le V hc hν hq π U axes (fun j => 4 * m j)
    hpos (hnorm.trans (le_add_of_nonneg_right zero_le_one)) hmean htail n
  obtain ⟨t, ht, hGibbs⟩ := joinOnly_entropy_le_promptSchurGibbs V hν axes U P W W_inv hW
    hInv basis w hw hSpectral m hHeat hEig hPrompt (fun _ => qflag) hβ
  refine ⟨t, ht, ?_⟩
  exact (div_le_div_of_nonneg_right (hGibbs.trans (add_le_add
    (mul_le_mul_of_nonneg_left hmean' (zero_le_one.trans hβ))
    (add_le_add_right hZlog _))) (sq_nonneg R)).trans hbudget

end QG.Scalar.Records
