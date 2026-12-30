import QG.Scalar.Laboratory.Communication.Offers.ProgrammeFollows
import QG.Scalar.Laboratory.Communication.Offers.ProgrammeCharge
import QG.Scalar.Laboratory.Communication.Offers.PassageDebit
import QG.Canonical.Calibrations

/-! The literal trial offer bill on the same waited stock and fresh output. -/

noncomputable section

open Set

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel
open ScalarModel.Lab (Program cell covers targetRow window)
open Canonical.Timing (Check StockBand)
open private comparedTrialOnOrdinary_row from QG.Scalar.Laboratory.Communication.Offers.ProgrammeFollows

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {c : Constants} {x : Realized c} {w : Field x} {j n : ℕ}

/-- Both covers transfer to the actual opening stock through its reduced
law. The actual and vacant debits use the original fresh output pull. -/
theorem TrialOffer.offerAt_of_charge
    {E : Equipment w (physicalS j) n} {z : Check} {direct : Bool} {ρ : State x.H}
    {t ε δ : ℝ} {β : Type} [Fintype β] {press : β → (StageIndex n → ℕ) → StageIndex n → ℕ}
    (o : TrialOffer E z direct ρ t press)
    (U : StockBand E.modes j ε) (hOrd : U.D = E.D) (install : Program → State x.H)
    (hCharge : ProgrammeCharge U E.ordinaryRows ρ (δ/4*c.mass))
    (hLocal : z.local) (ht : |t - z.whenOffered (physicalS j) n direct| ≤ 0.01 * cell (physicalS j) n)
    (hRows : t ∈ Icc (-physicalS j) (4 * physicalS j) → ∀ l f, o.compared.row l f ∈ E.ordinaryRows)
    (hCard : Fintype.card β ≤ Fintype.card ScalarModel.Lab.Flag)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) (hScale : baseMass j + 1 ≤ (physicalS j)^(0.05 : ℝ))
    {axes : Set (StageIndex n)} {zero : β} {inputs : Set (State (Register β))}
    (hZero : stateAt zero ∈ inputs)
    (hDisjoint : Disjoint ((E.trialGrid z).slots direct) axes)
    (hAt : o.fresh.supply.localAt o.fresh.split (supportedLabels x
      (Metric.ball (c.length • z.centre (physicalS j) n direct) (c.length * cell (physicalS j) n))))
    (hBlankBad : ∃ P, E.modes.check {v | ∀ i ∈ axes, v i = 0} P ∧
      let bad := if z.site.accept then o.fresh.reject else o.fresh.accept
      1 - probability o.fresh.supply.stock P +
        probability o.fresh.supply.stock (bad.adjoint * bad) ≤ δ) :
    let S := physicalS j
    let grid := E.trialGrid z
    let p := grid.entrance direct
    let lit := fun a ν =>
      covers p.dials ν n (targetRow S p.tag p.switch a) δ ∧
      covers grid.endDials ν n (targetRow S grid.endTag grid.endSwitch a) δ
    (∀ b ∈ Icc (-S) t, ∃ ν, Reduced (waitMap x ((b+S)*c.length)) ρ ν ∧ lit b ν) →
    (∀ input ∈ inputs, ∀ b ∈ Icc t (z.whenRead S n .second + window S n),
      ∃ ν, Reduced (o.fresh.output (b-t)) input ν ∧ lit b ν) →
    Canonical.Timing.offerAt (E.apparatus install) z direct ρ j n δ axes zero inputs grid t o.fresh := by
  intro S grid p lit hPre hPost
  obtain ⟨hDate, hStop⟩ := trial_offer_dates z direct E.hS E.hn hLocal ht
  have htSlab : t ∈ Icc (-physicalS j) (4 * physicalS j) := ⟨hDate.1, hDate.2.trans hStop⟩
  have htGuard : t ∈ Icc (-physicalS j) t := ⟨hDate.1, le_rfl⟩
  have hMass : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  have hr : 0 ≤ δ/4*c.mass := by positivity
  have hStock := o.stock_reduced
  have hStockCharge := hCharge.before htSlab.2 htGuard hStock
  have hStockFinite := (finiteCharge_fourMean_of_chargeError hr hStockCharge).1
  have hLit : lit t o.fresh.supply.stock := by
    obtain ⟨ν, hν, hLit⟩ := hPre t htGuard
    have hRead (B : Op x.H) : o.fresh.supply.stock.read B = ν.read B :=
      (hStock B).trans (hν B).symm
    dsimp only [lit] at hLit ⊢
    delta covers probability at hLit ⊢
    simpa only [hRead] using hLit
  let M := comparedTrialOnOrdinary hOrd.symm o.compared
  have hMembers (l : β) (f : Option β) : M.row l f ∈ E.ordinaryRows := by
    dsimp only [M]
    rw [comparedTrialOnOrdinary_row]
    exact hRows htSlab l f
  refine ⟨hDisjoint, hAt, hStock, hStockFinite, hLit, hBlankBad, ?_, ?_⟩
  · intro b hb
    obtain ⟨ν, hν, hCover⟩ := hPre b hb
    have hνCharge := hCharge.before htSlab.2 hb hν
    exact ⟨ν, hν, (finiteCharge_fourMean_of_chargeError hr hνCharge).1,
      prices_of_chargeError hScale hδ hδ' hνCharge hStockCharge, hCover⟩
  · intro input hi b hb
    obtain ⟨ν, hν, hCover⟩ := hPost input hi b hb
    obtain ⟨blank, hBlank, _⟩ := hPost (stateAt zero) hZero b hb
    have hActualCharge := hCharge.trial M hCard hDate hStop hMembers hb hStock hν
    have hBlankCharge := hCharge.trial M hCard hDate hStop hMembers hb hStock hBlank
    exact ⟨_, _, passageDebit_of_reduced_chargeErrors zero hScale hδ hδ' hStockFinite
      hν hBlank hActualCharge hBlankCharge, ν, hν, hCover⟩

end QG.Scalar.Measurements.Laboratory
